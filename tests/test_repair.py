import json, os, pathlib, subprocess, sys, tempfile, textwrap, unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
SPEC = '''# Toy

R01 • Refusals • all. Any operation may return a Refusal. A refusal is never turned into an empty answer.
R02 • Board • board. The operation show gives the note as get returned it. Paint is dry.

### Shared types

| Type | Definition |
|---|---|
| Id | `string` |
| Kind | `enum{open, shut}` |
| Reason | `enum{gone, invalid}` |
| Refusal | `{code: Reason; detail: string}` |
| Note | `{id: Id; kind: Kind; title: string; due: int?}` |

### Typed ports

| Port | Producer | Consumer | Operations |
|---|---|---|---|
| Notes | store | board | `get(id: Id): Note; all(): Note[]; watch(listener: any): void` |
| Board | board | user | `show(id: Id): Note; titles(): string[]; rename(id: Id, title: string): Note` |

### Interface use

| Consumer | Producer | Port | Operations used |
|---|---|---|---|
| board | store | Notes | get, all, watch |
'''
HEAD = '''from contracts import Note, Refusal, Reason


def create(options, notes):
    return Board(notes)


class Board:
    def __init__(self, notes):
        self._notes = notes
        self.seen = []
'''
TYPED = '''import type { Note, Notes, Refusal } from '../contracts/index.ts';
import { isRefusal } from '../contracts/index.ts';

export function create(notes: Notes) {
'''
STORE = '''
from contracts import Note, Kind, Reason, Refusal
NOTE = Note('1', Kind.open, 'Milk', None)
GONE = Refusal(Reason.gone, 'no such note')
class Store:
    def __init__(self, gone=False): self.gone = gone
    def get(self, id): return GONE if self.gone or id != '1' else NOTE
    def all(self): return GONE if self.gone else [NOTE]
    def watch(self, listener): self.listener = listener
'''


@unittest.skipUnless(os.environ.get('ARCHIMEDES') and os.environ.get('LEGIS'), 'ARCHIMEDES or LEGIS is not set')
class Repair(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.made = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.made.cleanup)
        cls.build = pathlib.Path(cls.made.name)
        (cls.build / 'spec.md').write_text(SPEC)
        subprocess.run([sys.executable, '-B', os.environ['LEGIS'] + '/contracts_gen.py', str(cls.build / 'spec.md'), str(cls.build)], check=True, capture_output=True)

    def setUp(self):
        self.box = tempfile.TemporaryDirectory()
        self.addCleanup(self.box.cleanup)
        self.home = pathlib.Path(self.box.name)
        self.out = self.home / 'code'

    def lay(self, body, file='app/board/__init__.py', head=HEAD):
        self.file, target = file, self.out / file
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(head + (textwrap.indent(textwrap.dedent(body), '    ') if head == HEAD else body))
        return target.read_text()

    def fire(self, language='python', **more):
        job = dict(dict(emit='repair', node='board', out=str(self.out), language=language, spec=str(self.build / 'spec.md'), paths=[str(self.build)], filled=[], tests=None, ruled_out=[]), **more)
        (self.home / 'job.json').write_text(json.dumps(job))
        done = subprocess.run([sys.executable, '-B', str(ROOT / 'engine.py'), str(self.home / 'job.json')], capture_output=True, text=True)
        self.noted = done.stderr
        told = json.loads(done.stdout)
        self.assertNotEqual(told['state'], 'failed', told)
        self.now = (self.out / self.file).read_text()
        return told

    def ask(self, code):
        done = subprocess.run([sys.executable, '-B', '-c', STORE + 'from app.board import create\n' + code], capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=f'{self.out}:{self.build}'))
        return done.stdout.strip() or done.stderr[-400:]

    def freeze(self, body):
        (self.home / 'tests').mkdir()
        (self.home / 'tests/test_board.py').write_text('import unittest\n' + STORE + 'from app.board import create\nclass T(unittest.TestCase):\n' + textwrap.indent(textwrap.dedent(body), '    '))
        return str(self.home / 'tests')

    def test_code_that_holds_is_clean_and_what_the_compiler_only_can_not_follow_is_left_alone(self):
        was = self.lay('''
            def show(self, id):
                got = self._notes.get(id)
                if isinstance(got, Refusal):
                    return got
                self.seen.append(got.due + 1)
                return got
            ''')
        told = self.fire()
        self.assertEqual((told['state'], told['answer'], told['files'], self.now), ('written', 'clean', {}, was))
        self.assertRegex(self.noted, '[1-9] reports, 0 of them faults')

    def test_repairs_without_a_rival_are_written_in_one_call(self):
        self.lay('''
            def show(self, id):
                if not id:
                    return Refusal(code='invalid', detail='empty')
                return Note(id=id, kind='open', title='', due=None)
            def titles(self):
                return [n.title for n in self._notes.all()]
            ''')
        told = self.fire()
        self.assertEqual(told['state'], 'written', told)
        for text in ('code=Reason.invalid', 'kind=Kind.open', 'from contracts import Kind', 'got = self._notes.all()\n', 'return [n.title for n in got]'):
            self.assertIn(text, self.now)
        self.assertEqual(self.ask('print(create(None, Store()).titles(), create(None, Store(True)).titles() == GONE)'), "['Milk'] True")
        self.assertEqual(self.fire()['answer'], 'clean')

    def test_a_refusal_is_not_dropped_where_the_contract_has_a_place_for_it(self):
        self.lay('''
            def titles(self):
                if self.seen:
                    return []
                notes = self._notes.all()
                return [n.title for n in notes]
            ''')
        self.assertEqual(self.fire()['state'], 'written')
        self.assertIn('if isinstance(notes, Refusal):\n            return notes\n', self.now)

    def test_one_cause_with_many_reports_is_one_repair_at_the_cause(self):
        self.lay('''
            def _find(self, id):
                if not id:
                    return Refusal(Reason.gone, 'no such note'), None
                return Note(id, self.seen[0], '', None), 1
            def show(self, id):
                note, place = self._find(id)
                if note is None:
                    return place
                self.seen.append(note.title)
                return note
            def rename(self, id, title):
                note, _ = self._find(id)
                if note is None:
                    return Refusal(Reason.gone, 'no such note')
                note.title = title
                return note
            ''')
        self.assertIn("no attribute 'title'", self.ask("print(create(None, Store()).show(''))"))
        told = self.fire()
        self.assertEqual((told['state'], told['answer']), ('written', 'app/board/__init__.py/_find, line 21: _find returns its refusal alone, and every reader looks at it first and hands it on'))
        self.assertEqual(self.ask("b = create(None, Store()); print(b.show('') == b.rename('', 'x') == GONE)"), 'True')
        self.assertEqual(self.fire()['answer'], 'clean')

    CALLBACK = '''
        def _on(self, id):
            note = self._notes.get(id)
            self.seen.append(note.title)
        def start(self):
            self._notes.watch(self._on)
        '''

    def test_where_nobody_gets_the_refusal_the_model_picks_among_what_fits(self):
        was = self.lay(self.CALLBACK)
        told = self.fire()
        names, ask = [r['name'] for r in told['rivals']], told['open'][0]
        first = ask['spot'] + ': look at the answer of self._notes.get first, on a refusal return'
        self.assertEqual((told['state'], names, self.now), ('choose', [first + ' the refusal', first], was))
        self.assertEqual((ask['asks'], ask['spot']), ('choose', 'app/board/__init__.py/_on, line 15'))
        for text in ('Cannot access attribute "title" for class "Refusal"', 'Notes.get(id: Id) -> Note | Refusal', 'R01 "Any operation may return a Refusal."', '          ' + names[1] + '\n'):
            self.assertIn(text, ask['text'])
        self.assertNotIn('Paint', ask['text'])
        self.assertEqual(self.fire(pick=names[1])['answer'], names[1])
        self.assertIn('if isinstance(note, Refusal):\n            return\n', self.now)
        self.assertEqual(self.fire()['answer'], 'clean')

    def test_a_repair_tried_before_is_not_offered_there_again_and_a_spot_can_be_passed_over(self):
        self.lay(self.CALLBACK)
        names = [r['name'] for r in self.fire()['rivals']]
        told = self.fire(ruled_out=[dict(change=n, why='it does not hold') for n in names])
        self.assertEqual((told['state'], told['open'][0]['asks']), ('none', 'node'))
        self.assertIn(names[0] + ': it does not hold', told['open'][0]['text'])
        told = self.fire(ruled_out=[dict(change=told['open'][0]['spot'], why='no repair came')])
        self.assertEqual((told['state'], told['open']), ('none', []))
        self.lay(self.CALLBACK + '''def _off(self, id):
            note = self._notes.get(id)
            self.seen.append(note.title)
        ''')
        self.fire(pick=names[1])
        self.assertEqual(len(self.fire(ruled_out=[dict(change=names[1], why='tried')])['rivals']), 2)

    NODE = '''
        def show(self, id):
            if id and self._notes.get(id).due:
                return self._notes.get(id)
            return Refusal(Reason.gone, '')
        '''

    def test_what_no_single_change_ends_goes_to_the_model_as_a_node(self):
        was = self.lay(self.NODE)
        told = self.fire()
        ask = told['open'][0]
        self.assertEqual((told['state'], ask['asks'], ask['spot'], self.now), ('none', 'node', 'app/board/__init__.py/show', was))
        for text in ('One node does not hold', 'OUTSIDE   show(id: Id) -> Note | Refusal', 'R02 "The operation show gives the note as get returned it."'):
            self.assertIn(text, ask['text'])
        lines = '        got = self._notes.get(id)\n        if isinstance(got, Refusal) or got.due:\n            return got\n        return Refusal(Reason.gone, \'\')\n'
        (self.out / self.file).write_text(was[:was.index('        if id and')] + lines)
        self.assertEqual(self.fire()['answer'], 'clean')

    def test_a_file_another_engine_wrote_is_never_repaired(self):
        was = self.lay('def titles(self):\n    return [n.title for n in self._notes.all()]\n')
        told = self.fire(filled=[self.file])
        self.assertEqual((told['state'], told['open'][0]['asks'], told['open'][0]['files'], self.now), ('none', 'engine', [self.file], was))

    def test_a_missing_mark_is_put_back(self):
        good = self.lay('def titles(self):\n    return sorted(self.seen)\n')
        (self.out / self.file).write_text(good.replace('(self.seen)', '(self.seen'))
        told = self.fire()
        self.assertEqual((told['state'], self.now), ('written', good))

    def test_names_that_both_compile_are_a_choice(self):
        was = self.lay('''
            def titles(self):
                title, titles = 'a', ['b']
                return titels
            ''')
        self.assertEqual({r['name'].split(': ')[1] for r in self.fire()['rivals']}, {'titels becomes titles', 'titels becomes title'})
        (self.out / self.file).write_text(was.replace('return titels', 'if self.seen:\n            return titels\n        return titles'))
        tests = self.freeze("""
            def test_titles(self): self.assertEqual(create(None, Store()).titles(), ['b'])
            """)
        self.assertEqual(self.fire(tests=tests)['state'], 'choose')          # the tests never come to this line

    def test_a_repair_that_loses_a_frozen_test_is_not_written(self):
        was = self.lay('def titles(self):\n    return [n.title for n in self._notes.all()]\n')
        tests = self.freeze('''
            def test_crash(self):
                with self.assertRaises(TypeError): create(None, Store(True)).titles()
            ''')
        told = self.fire(tests=tests)
        self.assertEqual((told['state'], self.now), ('none', was))
        self.assertIn('a frozen test then fails: test_board.T.test_crash', told['open'][0]['text'])

    def test_a_name_of_the_contract_is_brought_in(self):
        self.lay('def show(self, id):\n    return Note(id, Kind.open, "", None)\n')
        self.assertEqual(self.fire()['answer'].split(': ')[1], 'bring in Kind from the contract')
        self.assertIn('from contracts import Kind\n', self.now)

    def test_the_same_code_gives_the_same_answer(self):
        self.lay(self.CALLBACK)
        self.assertEqual(self.fire(), self.fire())

    def test_the_whole_app_is_read_with_each_feature_as_itself(self):
        self.lay('import app.board as board, app.store as store\n\n\ndef start(options):\n    return board.create(options, store.create(options))\n', 'app/__init__.py', '')
        self.lay('from contracts import Kind, Note, Reason, Refusal\n\n\ndef create(options):\n    return Store()\n\n\nclass Store:\n    def get(self, id):\n        return Refusal("gone", "none")\n', 'app/store/__init__.py', '')
        self.lay('def titles(self):\n    return [n.title for n in self._notes.all()]\n')
        told = self.fire(node='ROOT')
        self.assertEqual((told['state'], sorted(told['files'])), ('written', ['app/board/__init__.py', 'app/store/__init__.py']))
        self.assertIn('return got', self.now)
        self.assertEqual(self.fire(node='ROOT')['answer'], 'clean')

    # ---- TypeScript ----

    def typed(self, body):
        return self.lay(body, 'board/index.ts', TYPED)

    @unittest.skipUnless(os.environ.get('TYPESCRIPT'), 'TYPESCRIPT is not set')
    def test_typescript_hands_a_refusal_on(self):
        self.typed('''  const first = () => {
    return notes.all()[0];
  };
  return { titles: () => { const all = notes.all(); return all.map((n) => n.title); }, show: (id: string) => { const n = first(); return n.id === id ? n : n; } };
}
''')
        told = self.fire('typescript')
        self.assertEqual(told['state'], 'written', told)
        told = self.fire('typescript')
        while told['state'] == 'written' and told['answer'] != 'clean':
            told = self.fire('typescript')
        self.assertEqual(told.get('answer'), 'clean', (told, self.now))
        for text in ('const got = notes.all();\n    if (isRefusal(got)) return got;\n    return got[0];', 'if (isRefusal(all)) return all;', 'if (isRefusal(n)) return n;'):
            self.assertIn(text, self.now)

    @unittest.skipUnless(os.environ.get('TYPESCRIPT'), 'TYPESCRIPT is not set')
    def test_typescript_offers_every_word_of_a_kind_and_a_missing_mark(self):
        was = self.typed('''  return { show: (id: string): Note => ({ id, kind: 'opened', title: '' }) };
}
''')
        self.assertEqual([r['name'].split(': ')[1] for r in self.fire('typescript')['rivals']], ["'opened' becomes 'open'", "'opened' becomes 'shut'"])
        good = was.replace('opened', 'open')
        (self.out / self.file).write_text(good.replace("title: '' })", "title: '' }"))
        told = self.fire('typescript')
        self.assertEqual((told['state'], self.now), ('written', good))

    @unittest.skipUnless(os.environ.get('TYPESCRIPT'), 'TYPESCRIPT is not set')
    def test_typescript_asks_the_model_with_the_ways_the_function_has(self):
        was = self.typed('''  const say = (text: string) => text;
  notes.watch(() => {
    const a = notes.get('1');
    if (isRefusal(a)) return say(a.detail);
    const b = notes.get('2');
    say(b.title);
  });
  return {};
}
''')
        told = self.fire('typescript')
        self.assertEqual((told['state'], [r['name'].split('refusal ')[1] for r in told['rivals']], self.now), ('choose', ['return the refusal', 'return say(it.detail);'], was))
        self.assertIn('if (isRefusal(b)) return say(b.detail);', told['rivals'][1]['files'][self.file])


if __name__ == '__main__':
    unittest.main()
