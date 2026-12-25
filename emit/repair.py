"""Compiles a feature, takes one cause of what does not hold, and offers the repairs that end it. No model.

JOB  out        the folder that holds the code
     language   python or typescript
     paths      the folders this code imports from; `contracts/` of the run is in one of them
     spec       SPEC.md, for the sentences an agent is shown
     filled     files another engine wrote. They are never repaired here
     tests      the folder of the frozen tests, or null; `workspace`: what those tests read from the folder above them
     ruled_out  [{change, why}], the repairs that were tried or refused before, by the name they had among the rivals. A
                repair is named with its place, so the same one stays open elsewhere. A spot's own name passes it over

What `open` holds, one entry: `spot`, `files`, `text` for the model, and `asks`
     choose     several repairs fit
     node       nothing on the list fits: the whole function and its readers go to the model
     engine     the fault is in a file another engine wrote. No model gets it

The model names a rival, which comes back as `pick`, or writes its own repair in the files; the next call compiles that.

Every repair is tried in a copy: the compiler must stop naming this cause and name nothing new, no refused answer may be
dropped where the contract has a place for it, and every frozen test that passed must still pass. Repairs that have no
rival are written together, in one call. When none is left like that, the first cause with rivals is offered, then the
first with nothing that fits. No cause left: the answer is `clean`. Only spots left that were passed over: `none`, and
`open` is empty."""
import collections
import concurrent.futures
import importlib
import os
import re
import shutil
import sys
import tempfile
import time
from pathlib import Path

SKIP = {'node_modules', '__pycache__', 'contracts', '.git'}
ENDLESS = 10 ** 6                       # run_suite puts a limit of its own on TypeScript when it is given none


def answers(job):
    lang = importlib.import_module('lang.' + job['language'])
    out, paths = Path(job['out']).resolve(), [Path(p).resolve() for p in job.get('paths') or []]
    files = {str(p.relative_to(out)): p.read_text() for p in sorted(out.rglob('*')) if p.suffix in lang.ENDING and p.is_file() and not SKIP & set(p.relative_to(out).parts)}
    filled = {str(Path(f).resolve().relative_to(out)) if Path(f).is_absolute() else str(Path(f)) for f in job.get('filled') or []}
    law, refused = dict(lang.contract([out, *paths]), makes=makes(job)), {r['change']: r['why'] for r in job.get('ruled_out') or []}
    with tempfile.TemporaryDirectory() as box:
        bench = Bench(lang, files, job, law, paths, Path(box))
        causes = find(lang, bench, filled, refused)
        if not causes:
            return offer({'clean': {}}, [] if bench.passed_over else ['clean'])
        for c in causes:
            tries = [dict(r, edits={f: [tuple(e) for e in new] for f, new in r['edits'].items()}) for r in c['tries']]
            for r in tries if not c['syntax'] else ():
                r['change'], r['beside'] = f"{c['name']}: {r['change']}", r.get('beside') and f"{c['name']}: {r['beside']}"
            c['tries'] = [r for r in tries if r['change'] not in refused]
        bench.sift(causes)
        single = [c for c in causes if len(c['left']) == 1 and not c['covered']]
        if single:
            return bench.together([c['left'][0] for c in single])
        first = next((c for c in causes if c['left']), None) or node_of(causes[0], causes)
        by_name = {r['change']: r for r in first['tries']}
        left = [r['change'] for r in first['left']]
        ask = dict(spot=first['name'] if left else first['whole'], asks='choose' if left else 'engine' if first['filled'] else 'node', files=first['files'],
                   text=tell(lang, bench, first, left, job))
        return offer({n: apply(files, r['edits']) for n, r in by_name.items()}, left, [ask])


def makes(job):
    """{feature: its port}, from the table of the spec that names both."""
    found, at = {}, None
    for line in Path(job['spec']).read_text().split('\n') if job.get('spec') else ():
        cells = [c.strip() for c in line.strip().strip('|').split('|')] if line.startswith('|') else []
        if 'Port' in cells and 'Producer' in cells and 'Operations' in cells:
            at = cells.index('Producer'), cells.index('Port')
        elif not cells:
            at = None
        elif at and len(cells) > max(at) and not set(cells[0]) <= set('-: '):
            found[cells[at[0]]] = cells[at[1]]
    return found


def node_of(first, causes):
    """Everything that breaks in the same function is one job."""
    same = [c for c in causes if c['whole'] == first['whole'] and c['filled'] == first['filled']]
    if len(same) > 1:
        join = lambda key: list(dict.fromkeys(x for c in same for x in c['node'][key]))
        first = dict(first, reports=[r for c in same for r in c['reports']], tries=[r for c in same for r in c['tries']], files=sorted({f for c in same for f in c['files']}),
                     node=dict(node=join('node'), used=join('used'), inside=join('inside'), cause='\n'.join(dict.fromkeys(c['node']['cause'] for c in same))))
    return first


def offer(made, fits, still=()):
    return dict(answers=made, shows=lambda name: name in fits, does=lambda name: name, open=list(still))


def apply(files, edits):
    """-> {file: new text} of the files these edits change"""
    done = {}
    for file, changes in edits.items():
        text = files[file]
        for a, b, new in sorted(changes, key=lambda e: (e[0], e[1]), reverse=True):
            text = text[:a] + new + text[b:]
        done[file] = text
    return done


def find(lang, bench, filled, refused):
    """The causes, in the order of the code, each with its reports and the repairs that could end it."""
    files, found = bench.files, []
    unread = {}
    for r in lang.unread(files):
        unread.setdefault(r['file'], r)
    if unread:
        for f, r in unread.items():
            found.append(dict(name=f"{f}, line {r['line']}", whole=f, reports=[r], files=[f], filled=f in filled, syntax=True, feature=None, spot=None, node=None,
                              tries=[] if f in filled else lang.syntax_repairs(f, files[f], r)))
        bench.passed_over = [c['name'] for c in found if {c['name'], c['whole']} & set(refused)]
        return sorted((c for c in found if not {c['name'], c['whole']} & set(refused)), key=lambda c: c['filled'])
    bench.base = bench.compile({'': files})['']
    own = {Path(f).parts[0].split('.')[0] for f in files}
    faults = [r for r in bench.base if lang.is_fault(r, bench.law, own)]
    print(f'{len(bench.base)} reports, {len(faults)} of them faults', file=sys.stderr)
    if not faults:
        return []
    parts = {}                                                    # in the whole app two features may use one name for two things
    for f in files:
        parts.setdefault(lang.owner(f, bench.job['node'], bench.law), {})[f] = files[f]
    for who, own_files in parts.items():
        mine = [r for r in faults if r['file'] in own_files]
        feature = lang.Feature(own_files, who, bench.law, filled) if mine else None
        for c in feature.causes(mine, bench.paths) if mine else ():
            at = {r['file'] for r in c['reports']}
            found.append(dict(c, name=f"{c['node']['name']}, line {c['reports'][0]['line']}", whole=c['node']['name'], syntax=False, feature=feature, files=sorted(at), filled=bool(filled & at)))
    bench.passed_over = [c['name'] for c in found if {c['name'], c['whole']} & set(refused)]
    return sorted((c for c in found if not {c['name'], c['whole']} & set(refused)), key=lambda c: c['filled'])


class Bench:
    """Where repairs are tried."""

    def __init__(self, lang, files, job, law, paths, box):
        self.lang, self.files, self.job, self.law, self.paths, self.box = lang, files, job, law, paths, box
        self.base, self.count, self.passed, self.passed_over = [], 0, None, []

    def compile(self, trees):
        self.count += 1
        box = self.box / f'c{self.count}'
        box.mkdir()
        return self.lang.compile_all(trees, self.job['node'], self.paths, self.law, box)

    @staticmethod
    def key(report):
        """The same for a report before and after a repair: no line, no refusal among the types, no list of what a port lacks."""
        words = re.sub(r"(['\"(])Refusal \| | \| Refusal\b", r'\1', report['words'])
        return report['file'], report['inside'], report['rule'], re.split(r'(?<=is incompatible with protocol )', words)[0]

    def around(self, changed):
        """The changed files and their neighbours, as they are read together."""
        homes = {str(Path(f).parent) for f in changed}
        return {**{f: t for f, t in self.files.items() if str(Path(f).parent) in homes}, **changed}

    def said(self, tree, reports, ends):
        """None when the compiler accepts this copy, else what it says. ends: the reports that must be gone."""
        before = collections.Counter(self.key(r) for r in self.base if r['file'] in tree)
        after = collections.Counter(self.key(r) for r in reports)
        fresh = after - before
        if fresh:
            return 'the compiler then says: ' + next(iter(fresh))[3]
        for k, n in collections.Counter(self.key(r) for r in ends if r['file'] in tree).items():
            if after[k] > before[k] - n:
                return 'the compiler still says: ' + k[3]
        if any(r['file'] not in tree for r in ends):
            return 'it does not reach every place this cause breaks'

    def sift(self, causes):
        """Leaves in `left` the repairs that fit, one for each thing they do; the others get their `why`."""
        trees = {}
        for i, c in enumerate(causes):
            for j, r in enumerate(c['tries']):
                r['texts'] = apply(self.files, r['edits'])
                trees[i, j] = self.around(r['texts'])
        told = self.compile(trees) if trees else {}
        for i, c in enumerate(causes):
            for j, r in enumerate(c['tries']):
                if c['syntax']:
                    r['why'], r['said'] = None, len(told[i, j])
                else:
                    r['tree'], r['told'] = trees[i, j], told[i, j]
                    r['why'] = 'it drops the refusal, and the contract has a place for it' if r['hides'] else self.said(trees[i, j], told[i, j], c['reports'])
            if c['syntax'] and c['tries']:
                least = min(r['said'] for r in c['tries'])
                for r in c['tries']:
                    r['why'] = 'the compiler accepts another repair with fewer reports' if r['said'] > least else None
            for r in c['tries']:                              # dropping a refusal is a choice only beside handing it on
                if r.get('beside') and any(o['change'] == r['beside'] and o['why'] for o in c['tries']):
                    r['why'] = r['why'] or 'it drops the refusal, and handing it on does not fit'
        some = [r for c in causes for r in c['tries'] if not r['why']]
        for r, why in zip(some, self.run_tests([r['texts'] for r in some])):
            r['why'] = why
        for c in causes:
            kinds = {}
            for r in c['tries']:
                if not r['why']:
                    kinds.setdefault(tuple((f, self.lang.meaning(t)) for f, t in sorted(r['texts'].items())), r)
            c['left'] = list(kinds.values())
            if len(c['left']) == 1 and c['left'][0].get('lost'):       # handing it on is no answer where nobody gets it
                c['left'][0]['why'] = f"nobody gets the refusal where {', '.join(c['left'][0]['lost'])} ends"
                c['left'] = []
        # A cause that also ends with the repair of another one is left to the next call.
        for i, c in enumerate(causes):
            others = [(k, o['left'][0]) for k, o in enumerate(causes) if k != i and not o['syntax'] and len(o['left']) == 1]
            c['covered'] = not c['syntax'] and any((len(causes[k]['reports']), -k) > (len(c['reports']), -i) and not self.said(r['tree'], r['told'], c['reports'] + causes[k]['reports']) for k, r in others)

    def together(self, repairs):
        """All repairs without a rival in one answer, if they also fit together; else the first of them alone."""
        edits, taken = {}, []
        for r in repairs:
            if all(clear(edits.get(f, []), new) for f, new in r['edits'].items()):
                taken.append(r)
                for f, new in r['edits'].items():
                    edits[f] = sorted({*edits.get(f, []), *new})
        made = apply(self.files, edits)
        if len(taken) > 1:
            told = self.compile({'': {**self.files, **made}})['']
            worse = collections.Counter(self.key(r) for r in told) - collections.Counter(self.key(r) for r in self.base) if self.base else ()
            lost = None if worse else self.run_tests([made])[0]
            if worse or lost:
                print('not together:', lost or next(iter(worse)), file=sys.stderr)
                taken, made = repairs[:1], apply(self.files, repairs[0]['edits'])
        name = '; '.join(r['change'] for r in taken)
        return offer({name: made}, [name])

    def run_tests(self, changes):
        """[None or which frozen test no longer passes] for each {file: text}"""
        tests = self.job.get('tests')
        if not tests or not changes or not any(Path(tests).rglob('*')):
            return [None] * len(changes)
        from engine import place
        sys.path.insert(0, str(place('LEGIS')))
        import run_suite
        stand = self.box / 'stand'
        if not stand.exists():
            for p in [*self.paths, Path(self.job['out']).resolve()]:
                shutil.copytree(p, stand, dirs_exist_ok=True, ignore=shutil.ignore_patterns('__pycache__', 'node_modules', '.git'))

        def passed(changed, limit):
            with tempfile.TemporaryDirectory(dir=self.box) as copy:
                shutil.copytree(stand, copy, dirs_exist_ok=True)
                for f, t in changed.items():
                    (Path(copy) / f).write_text(t)
                rows = run_suite.run(tests, copy, [], timeout=limit, workspace=self.job.get('workspace'))
            return {r['id'] for r in rows if r['result'] == 'passed'}
        if self.passed is None:
            began = time.time()
            self.passed = passed({}, ENDLESS)
            self.took = time.time() - began
            print(f'{len(self.passed)} frozen tests pass as the code stands', file=sys.stderr)
        # A copy that takes ten times as long as the code it came from no longer ends as that code does.
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
            lost = pool.map(lambda c: sorted(self.passed - passed(c, 10 * self.took)), changes)
            return ['a frozen test then fails: ' + x[0] if x else None for x in lost]


def clear(old, new):
    """Two sets of edits that do not touch the same place. The same line brought in twice is one edit."""
    return all(e == o or e[1] < o[0] or o[1] < e[0] or 'import ' in e[2] and 'import ' in o[2] and e[:2] == o[:2] for e in new for o in old)


# ---- what the agent is told -------------------------------------------------------------------------------------------

ORDER = '''1. it obeys LAW,
2. everything in READS IT still works,
3. it takes away no check and no refusal,
4. it changes the least.'''


def tell(lang, bench, cause, left, job):
    reports, law, feature = cause['reports'], bench.law, cause['feature']
    who = feature.node if feature else job['node']
    out = [(r['change'], r['why']) for r in job.get('ruled_out') or []] + [(r['change'], r['why']) for r in cause['tries'] if r.get('why')]
    if cause['syntax']:
        r = reports[0]
        spot = dict(spot=lang.lines_of(bench.files[r['file']], r['line']), used=set(), feeds=[], reads=[])
        node = dict(node=[r['file'] + '\n' + spot['spot']], used=set(), inside=[], cause=f"{r['file']}, line {r['line']}")
    else:
        spot, node = cause['spot'], cause['node']
    refusal = any('Refusal' in r['words'] for r in reports)
    row = lambda name, *rows: '\n'.join(f'{name if i == 0 else "":<10}{line}' for i, line in enumerate(x for r in rows or ('-',) for x in (str(r).split('\n')))) or name
    many = lambda rows: rows or ['-']
    near = feature.near if feature else ()
    lines = lambda used: [f'{port}.{line}' for port, ops in law['ports'].items() if port in near for o, line in ops.items() if o in used]
    said = lambda r: f"{r['file']}, line {r['line']}, column {r['col'] + 1}: {r['words']}"
    ruled = many([f'{c}: {w}' for c, w in out])
    if left:
        return '\n'.join(['One spot does not hold. Repair it.', '', row('FAULT', who, *map(said, reports)), row('SPOT', spot['spot']),
                          row('LAW', *many(lines(spot['used']) + sentences(job, who, spot['used'], refusal))), row('FEEDS IT', *many(spot['feeds'])), row('READS IT', *many(spot['reads'])),
                          row('STILL FIT', *left), row('RULED OUT', *ruled), '',
                          'Choose the repair that wins over every other one in STILL FIT, in this order:', ORDER, '',
                          'Answer in one of two ways:',
                          'PICK      your `pick` is the whole line of that repair in STILL FIT, letter for letter.',
                          'REPAIR    no `pick`: write a repair that is not listed, if it wins over all of them, in your copy. Change only the lines in SPOT.',
                          '          If the spot cannot hold it, change the function or line where the wrong value is made.'])
    broken_ops = [o for o in node['inside'] if feature and o in feature.operations]
    return '\n'.join(['One node does not hold in several places for one cause. Repair the node.', '', row('CAUSE', who, node['cause']),
                      row('FAULTS', *(f"{said(r)}\n    {bench.files[r['file']].split(chr(10))[r['line'] - 1].strip()}" for r in reports)), row('NODE', *many(node['node'])),
                      row('LAW', *many(lines({*node['used'], *node['inside']}) + sentences(job, who, {*node['used'], *node['inside']}, refusal))),
                      row('OUTSIDE', *many([feature.operations[o] for o in broken_ops])), row('RULED OUT', *ruled), '',
                      'Make every place in FAULTS hold with one repair at the cause, then bring each reader in line with it.',
                      'Nothing in OUTSIDE may change. Take away no check and no refusal. Change no function that is not in NODE.', '',
                      'Write the repair in your copy, then go through FAULTS once more and see that each line now holds.'])


def sentences(job, who, used, refusal):
    """What the spec says about these operations to this feature or to all, word for word."""
    if not job.get('spec'):
        return []
    found, words = [], [re.escape(o) for o in sorted(used) if len(o) > 2]
    about = re.compile(r'\b(' + '|'.join(words + ['Refusals?'] * refusal) + r')\b') if words or refusal else None
    for m in re.finditer(r'(?m)^((?:[A-Z]+-)?R\d+) • ([^•\n]+) • ([^.\n]+)\. (.*)$', Path(job['spec']).read_text()):
        if about and re.search(r'\ball\b|(?<![\w-])' + re.escape(who) + r'(?![\w-])', m[3]):
            found += [f'{m[1]} "{s}"' for s in re.split(r'(?<=[.!?])\s+(?=[A-Z`])', m[4]) if about.search(s)]
    return found
