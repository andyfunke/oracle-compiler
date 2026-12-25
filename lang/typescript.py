"""TypeScript: the same questions as python.py, answered by typescript.mjs with the compiler's own trees. No model."""
import json
import re
import subprocess
from pathlib import Path

from lang.python import lines_of, owner                                                  # the same for every language

ENDING = ('.ts', '.tsx')


def ask(**what):
    done = subprocess.run(['node', str(Path(__file__).with_suffix('.mjs'))], input=json.dumps(what), capture_output=True, text=True)
    if done.returncode:
        raise RuntimeError('typescript.mjs: ' + done.stderr.strip()[-400:])
    return json.loads(done.stdout)


def contract(paths):
    for path in paths:
        home = Path(path) / 'contracts'
        if (home / 'index.ts').exists():
            lists = home / 'connections.json'
            return dict(ask(do='contract', text=(home / 'index.ts').read_text()), given=json.loads(lists.read_text()) if lists.exists() else {})
    return dict(enums={}, records={}, ports={}, given={}, tests_refusal=False)


def unread(files):
    return ask(do='unread', files=files)


def compile_all(trees, node, paths, law, box):
    told = ask(do='compile', trees={str(i): t for i, t in enumerate(trees.values())}, paths=[str(p) for p in paths], law=law)
    return dict(zip(trees, told.values()))


def is_fault(report, law, own):
    words, rule = report['words'], report['rule']
    if rule in ('syntax', 'TS2305', 'TS2552', 'TS2724', 'TS2554', 'TS2555'):             # no such export or name, wrong number of parts
        return True
    if rule == 'TS2304':
        return True
    if rule == 'TS2307':
        return bool(re.search(r"module '\.", words))
    if 'Refusal' in law['records'] and re.search(r'\bRefusal\b', words):
        return True
    known = {*law['enums'], *law['records'], *law['ports']}
    if re.match(r"Property '\w+' does not exist on type '(\w+)'", words):
        return re.match(r"Property '\w+' does not exist on type '(\w+)'", words)[1] in known
    pair = re.findall(r"Type '([^']*)' is not assignable to type '([^']*)'", words) + re.findall(r"type '([^']*)' is not assignable to parameter of type '([^']*)'", words)
    return any(have not in ('undefined', 'null') and 'undefined' not in have and want in known for have, want in pair[-1:])


class Feature:
    def __init__(self, files, node, law, filled):
        self.files, self.node, self.law, self.filled = files, node, law, sorted(filled)
        me = [law['makes'][p] for p in dict.fromkeys(owner(f, node, law) for f in files) if p in law['makes']]
        self.near = {*me, *(port for f in files for _, port in law['given'].get(owner(f, node, law), []))}
        self.operations = {o: line for port in me for o, line in law['ports'].get(port, {}).items()}

    def causes(self, reports, paths):
        return ask(do='read', files=self.files, reports=reports, paths=[str(p) for p in paths], law=self.law, filled=self.filled,
                   operations=self.operations, handed=sorted({o for port in self.near for o in self.law['ports'].get(port, {})}), tests_refusal=self.law['tests_refusal'])


def syntax_repairs(file, text, report):
    return ask(do='syntax', file=file, text=text, report=report)


def meaning(text):
    return re.sub(r'\s+', ' ', text)
