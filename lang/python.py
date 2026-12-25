"""Python: the compiler's reports, what they go back to, and the single repairs that could end them. No model.

A repair is dict(change, edits {file: [(from, to, text)]}, hides). hides is True where a refused answer would be dropped
though the contract has a place for it further out. Nothing here is written into the code: the caller tries it first."""
import ast
import bisect
import builtins
import difflib
import io
import json
import re
import subprocess
import tokenize
import warnings
from pathlib import Path

ENDING = ('.py',)
MARKS = '()[]{},:'
warnings.simplefilter('ignore')


class Source:
    """One file: its tree and the way between the compiler's places and the text."""

    def __init__(self, name, text):
        self.name, self.text, self.starts, self.up = name, text, [0], {}
        for m in re.finditer('\n', text):
            self.starts.append(m.end())
        self.tree = ast.parse(text)
        for node in ast.walk(self.tree):
            for child in ast.iter_child_nodes(node):
                self.up[child] = node

    def line(self, i):
        return self.text[self.starts[i]:self.starts[i + 1] if i + 1 < len(self.starts) else len(self.text)]

    def at(self, line, col):                                         # the compiler counts characters
        return self.starts[line - 1] + col

    def span(self, node):                                            # ast counts bytes
        def place(line, col):
            row = self.line(line - 1)
            return self.starts[line - 1] + (col if row.isascii() else len(row.encode()[:col].decode()))
        return place(node.lineno, node.col_offset), place(node.end_lineno, node.end_col_offset)

    def code(self, node):
        a, b = self.span(node)
        return self.text[a:b]

    def above(self, node):
        while node in self.up:
            node = self.up[node]
            yield node

    def function(self, node):
        return next((n for n in [node, *self.above(node)] if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))), None)

    def statement(self, node):
        return next((n for n in [node, *self.above(node)] if isinstance(n, ast.stmt)), None)

    def expression(self, a, b):
        """The outermost expression that stands exactly at a:b, else the smallest one around it."""
        best = None
        for n in ast.walk(self.tree):
            if isinstance(n, ast.expr) and hasattr(n, 'lineno'):
                x, y = self.span(n)
                if x <= a and b <= y and (best is None or (y - x) < best[0]):
                    best = (y - x, n)
        return best and best[1]

    def line_of(self, offset):
        return bisect.bisect_right(self.starts, offset)


# ---- the contract and the ports ---------------------------------------------------------------------------------------

def contract(paths):
    """-> dict(enums {name: {value: member}}, records {name: [field]}, ports {name: {operation: its line}}, given {feature: ports})"""
    for path in paths:
        home = Path(path) / 'contracts'
        if (home / '__init__.py').exists():
            text = (home / '__init__.py').read_text()
            enums, records, ports = {}, {}, {}
            for n in ast.parse(text).body:
                if not isinstance(n, ast.ClassDef):
                    continue
                bases = {getattr(b, 'id', getattr(b, 'attr', '')) for b in n.bases}
                if 'Enum' in bases:
                    enums[n.name] = {s.value.value: s.targets[0].id for s in n.body if isinstance(s, ast.Assign) and isinstance(s.value, ast.Constant)}
                elif 'Protocol' in bases:
                    ports[n.name] = {f.name: ast.get_source_segment(text, f).removeprefix('def ').removesuffix(': ...').replace('(self, ', '(').replace('(self)', '()')
                                     for f in n.body if isinstance(f, ast.FunctionDef)}
                else:
                    records[n.name] = [s.target.id for s in n.body if isinstance(s, ast.AnnAssign)]
            lists = home / 'connections.json'
            return dict(enums=enums, records=records, ports=ports, given=json.loads(lists.read_text()) if lists.exists() else {})
    return dict(enums={}, records={}, ports={}, given={})


def snake(name):
    return re.sub(r'[\W_]+', '_', re.sub(r'(?<=[a-z0-9])(?=[A-Z])', '_', name)).strip('_').lower()


def owner(file, node, law):
    """The feature a file belongs to: named in its path, else the feature of the job."""
    names = {snake(n): n for n in [*law['given'], *law['makes']]}
    return next((names[snake(p)] for p in reversed(Path(file).with_suffix('').parts) if snake(p) in names), node)


def opened(files, node, law):
    """The code as the compiler reads it: every part a feature is handed carries its port as type, and a feature's own test
    for a refusal says what it proves. Only types, on the same lines, and only in the copy the compiler reads.
    -> {file: (text, {line: [(column, how much longer)]})}"""
    trees, notes = {}, {f: [] for f in files}
    for file, text in files.items():
        try:
            trees[file] = Source(file, text)
        except (SyntaxError, ValueError):
            pass
    of_port = law['makes']
    for file, source in trees.items():
        me = owner(file, node, law)
        given = law['given'].get(me, [])
        classes = {c.name: (f, c) for f, s in trees.items() if owner(f, node, law) == me for c in s.tree.body if isinstance(c, ast.ClassDef)}
        for n in ast.walk(source.tree):
            if isinstance(n, ast.FunctionDef) and re.fullmatch('_*is_?refusal', n.name.lower()) and n.args.args and not re.search('TypeIs|TypeGuard', ast.unparse(n.returns or n)) \
                    and 'Refusal' in law['records'] and any('isinstance' in ast.unparse(s) and 'Refusal' in ast.unparse(s) for s in n.body):
                put_type(source, notes[file], n, '"_TI[_C.Refusal]"', True)
        for make in source.tree.body:
            if not isinstance(make, ast.FunctionDef) or not given:
                continue
            built = [c for c in ast.walk(make) if isinstance(c, ast.Call) and isinstance(c.func, ast.Name) and c.func.id in classes]
            free = [a for a in make.args.args if a.arg not in ('self', 'options')]
            if not built or make.args.vararg or len(free) != len(given) or make.name.startswith('_'):
                continue
            types = {a.arg: f'"_C.{port}"' for a, (_, port) in zip(free, given)}
            for a in free:
                put_type(source, notes[file], a, types[a.arg])
            if me in of_port:
                put_type(source, notes[file], make, f'"_C.{of_port[me]} | _C.Refusal"' if 'Refusal' in law['records'] else f'"_C.{of_port[me]}"')
            for call in built:
                where, c = classes[call.func.id]
                for init in (f for f in c.body if isinstance(f, ast.FunctionDef) and f.name == '__init__'):
                    for value, a in zip(call.args, init.args.args[1:]):
                        if isinstance(value, ast.Name) and value.id in types:
                            put_type(trees[where], notes[where], a, types[value.id])
    out = {}
    for file, text in files.items():
        moved = {}
        if notes[file]:
            for a, b, new in sorted(set(notes[file]), reverse=True):
                text = text[:a] + new + text[b:]
                line = trees[file].line_of(a)
                moved.setdefault(line, []).append((a - trees[file].starts[line - 1], len(new) - (b - a)))
            text = text.rstrip('\n') + '\nimport contracts as _C\nfrom typing_extensions import TypeIs as _TI\n'
        out[file] = text, moved
    return out


def put_type(source, notes, node, type_, over=False):
    if isinstance(node, ast.arg):
        if node.annotation is None:
            notes.append((source.span(node)[1],) * 2 + (': ' + type_,))
        elif ast.unparse(node.annotation) in ('Any', 'object', 'typing.Any'):
            notes.append((*source.span(node.annotation), type_))
    elif node.returns is None or over:
        if node.returns is not None:
            notes.append((*source.span(node.returns), type_))
            return
        colon = head_end(source, node)
        notes.append((colon, colon, ' -> ' + type_))


def head_end(source, node):
    """Where the colon stands that ends the head of a function."""
    a = source.span(node)[0]
    depth, starts = 0, source.starts
    for t in tokenize.generate_tokens(io.StringIO(source.text[a:]).readline):
        if t.type == tokenize.OP:
            depth += (t.string in '([{') - (t.string in ')]}')
            if t.string == ':' and not depth:
                return a + t.start[1] if t.start[0] == 1 else starts[source.line_of(a) + t.start[0] - 2] + t.start[1]
    raise ValueError('a function without a body')


# ---- the compiler -----------------------------------------------------------------------------------------------------

def broken(file, text):
    """The first place Python itself can't read, or None."""
    try:
        compile(text, file, 'exec', dont_inherit=True)
    except (SyntaxError, ValueError) as error:
        line = max(1, min(getattr(error, 'lineno', 1) or 1, text.count('\n') + 1))
        col = max(0, (getattr(error, 'offset', 1) or 1) - 1)
        return dict(file=file, line=line, col=col, end_line=line, end_col=col + 1, rule='syntax', inside='', words=getattr(error, 'msg', None) or str(error))


def unread(files):
    return [r for r in (broken(f, t) for f, t in files.items()) if r]


def compile_all(trees, node, paths, law, box):
    """{name: {file: text}} -> {name: [report]}, all in one start of the compiler."""
    box, found, moves, places = Path(box), {k: [] for k in trees}, {}, {}
    stand, names = [str(Path(p).resolve()) for p in paths], {f't{i}': k for i, k in enumerate(trees)}
    for folder, name in names.items():
        for file, (text, moved) in opened(trees[name], node, law).items():
            target = box / folder / file
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
            moves[folder, file] = moved
    whole = [str(box / f) for f, k in names.items() if k == '']
    (box / 'pyrightconfig.json').write_text(json.dumps(dict(include=list(names), executionEnvironments=[
        dict(root=f, extraPaths=([] if k == '' else whole) + stand) for f, k in names.items()])))
    done = subprocess.run(['pyright', '--outputjson', '-p', str(box)], capture_output=True, text=True)
    try:
        told = json.loads(done.stdout)['generalDiagnostics']
    except (ValueError, KeyError):
        raise RuntimeError('pyright: ' + (done.stderr or done.stdout)[-300:])
    for d in told:
        if d['severity'] != 'error':
            continue
        folder, _, file = str(Path(d['file']).resolve().relative_to(box.resolve())).partition('/')
        a, b = d['range']['start'], d['range']['end']
        back = lambda p: p['character'] - sum(min(more, p['character'] - col) for col, more in moves[folder, file].get(p['line'] + 1, ()) if p['character'] > col)
        found[names[folder]].append(dict(file=file, inside=around(places, trees[names[folder]][file], a['line'] + 1), line=a['line'] + 1, col=back(a), end_line=b['line'] + 1, end_col=back(b),
                                         rule=d.get('rule', 'syntax'), words=re.sub(r'(?<![\w.])t\d+\.(?=\w)', '', re.sub(r'\s+', ' ', d['message']).strip())))
    return found


def around(places, text, line):
    """The innermost function or class around a line, by name."""
    if text not in places:
        places[text] = sorted(((n.lineno, n.end_lineno, n.name) for n in ast.walk(ast.parse(text)) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))), reverse=True)
    return next((name for a, b, name in places[text] if a <= line <= b), '')


def is_fault(report, law, own):
    """A report that proves a mistake: the code can't be read, a name does not exist, a call has the wrong parts, or a value
    is not what the contract says. The rest only says that the compiler can't follow, and working code has many of those."""
    words, rule = report['words'], report['rule']
    if rule in ('syntax', 'reportUndefinedVariable'):
        return True
    if rule == 'reportMissingImports':
        name = re.search(r'Import "([^"]+)"', words)
        return bool(name) and (name[1][0] == '.' or name[1].split('.')[0] in own)
    if rule == 'reportCallIssue':
        return bool(re.match(r'Arguments? missing|Expected \d+ (more )?positional|No parameter named', words))
    if 'is unknown import symbol' in words:
        return True
    if 'is incompatible with protocol' in words:
        return False
    known = {*law['enums'], *law['records'], *law['ports']}
    if set(re.findall(r'for class "(?:type\[)?(\w+)\]?"', words)) & known:
        return True
    if re.search(r'(?<![\w.])Refusal(?![\w.])', words) and 'Refusal' in known:
        return True
    pair = re.findall(r'"([^"]*)" is not assignable to (?:[a-z]+ )*"([^"]*)"', words)
    return bool(pair) and pair[-1][0] != 'None' and pair[-1][1] in known


# ---- from a report back to its cause ----------------------------------------------------------------------------------

class Feature:
    """All files of a feature, with who calls whom."""

    def __init__(self, files, node, law, filled=()):
        self.law, self.node, self.filled = law, node, set(filled)
        self.sources = {f: Source(f, t) for f, t in files.items() if not broken(f, t)}
        self.makers, self.calls, self.named = {}, {}, set()
        for s in self.sources.values():
            for n in ast.walk(s.tree):
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    self.makers.setdefault(n.name, []).append((s, n))
                elif isinstance(n, ast.Call) and self.own_call(n):
                    self.calls.setdefault(self.own_call(n), []).append((s, n))
                elif isinstance(n, (ast.Name, ast.Attribute)) and isinstance(n.ctx, ast.Load) and not (isinstance(s.up.get(n), ast.Call) and s.up[n].func is n):
                    self.named.add(n.id if isinstance(n, ast.Name) else n.attr)
        me = [law['makes'][p] for p in dict.fromkeys(owner(f, node, law) for f in files) if p in law['makes']]
        self.near = {*me, *(port for f in files for _, port in law['given'].get(owner(f, node, law), []))}
        self.handed = {o for port in self.near for o in law['ports'].get(port, {})}
        self.operations = {o: line for port in me for o, line in law['ports'].get(port, {}).items()}

    @staticmethod
    def own_call(call):
        """`name(...)` or `self.name(...)`: a call that may stay inside the feature."""
        f = call.func
        return f.id if isinstance(f, ast.Name) else f.attr if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.value.id in ('self', 'cls') else None

    def maker(self, call):
        found = self.makers.get(self.own_call(call) or '', [])
        return found[0] if len(found) == 1 else None

    def expression(self, report):
        s = self.sources[report['file']]
        a, b = s.at(report['line'], report['col']), s.at(report['end_line'], report['end_col'])
        node = s.expression(a, b)
        if isinstance(node, ast.Attribute) and report['rule'] == 'reportAttributeAccessIssue' and s.span(node)[1] == b and s.span(node.value)[1] <= a:
            return s, node.value
        return s, node

    def cause(self, report):
        """(kind, source, node): where the wrong value is made: 'maker', a function of this feature; 'call', an operation of a
        part it is handed; else the 'spot' the compiler names."""
        s, start = self.expression(report)
        return self.made_by(s, start, set()) or ('spot', s, start)

    def made_by(self, s, node, seen):
        while node is not None and node not in seen:
            seen.add(node)
            if isinstance(node, ast.Await):
                node = node.value
            elif isinstance(node, ast.Call):
                made = self.maker(node)
                if made:
                    return 'maker', *made
                if getattr(node.func, 'attr', '') in self.handed:
                    return 'call', s, node
                return next(filter(None, (self.made_by(s, a, seen) for a in [*node.args, *(k.value for k in node.keywords)])), None)
            elif isinstance(node, ast.Name):
                node = self.given_by(s, node)
            else:
                return None

    def given_by(self, s, name):
        """The value last put into this name before it is read here, in the same function."""
        inside, here, best = s.function(name) or s.tree, s.span(name)[0], None
        for n in ast.walk(inside):
            value = targets = None
            if isinstance(n, ast.Assign):
                value, targets = n.value, n.targets
            elif isinstance(n, (ast.AnnAssign, ast.NamedExpr)) and n.value:
                value, targets = n.value, [n.target]
            elif isinstance(n, (ast.For, ast.comprehension)):
                value, targets = n.iter, [n.target]
            if value is None or s.span(value)[0] >= here or name in ast.walk(value):
                continue
            if any(isinstance(t, ast.Name) and t.id == name.id for x in targets for t in ast.walk(x)) and (best is None or s.span(value) > s.span(best)):
                best = value
        return best

    def causes(self, reports, paths):
        """Every cause with its reports, the repairs that could end it, and what an agent would be shown."""
        found = {}
        for r in reports:
            kind, s, node = cause = self.cause(r)
            found.setdefault((kind, s.name, getattr(node, 'lineno', 0), getattr(node, 'col_offset', 0)), (cause, []))[1].append(r)
        return [dict(reports=rs, tries=self.repairs(c, rs), spot=self.spot_text(c, rs), node=self.node_text(c, rs)) for c, rs in found.values()]

    # ---- repairs ----

    def spell(self, s, name):
        """How this file writes a contract name, and the edit that brings it in when it is missing."""
        after = None
        for n in s.tree.body:
            if isinstance(n, ast.ImportFrom) and n.module == 'contracts' and not n.level:
                for a in n.names:
                    if a.name == name:
                        return a.asname or name, []
                after = n
            elif isinstance(n, ast.Import):
                for a in n.names:
                    if a.name == 'contracts':
                        return f'{a.asname or a.name}.{name}', []
        if after is None:
            body = s.tree.body
            head = [n for i, n in enumerate(body) if isinstance(n, ast.ImportFrom) and n.module == '__future__' or i == 0 and isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant)]
            after = head[-1] if head else None
        place = s.starts[min(after.end_lineno, len(s.starts) - 1)] if after else 0
        new = f'from contracts import {name}\n'
        return name, [(place, place, new if not place or s.text[place - 1] == '\n' else '\n' + new)]

    def look_first(self, s, call, then='it', was='', unpack=False):
        """Looks at a refused answer before it is used. then: 'it' hands it on, else the statement to run instead, in which
        `was` is the name the answer had where that statement comes from.
        None where the answer can't be looked at first without changing what else runs."""
        call = s.up[call] if isinstance(s.up.get(call), ast.Await) else call
        st, inside = s.statement(call), s.function(call)
        if inside is None or then == 'it' and (inside.name == '__init__' or any(isinstance(n, (ast.Yield, ast.YieldFrom)) for n in ast.walk(inside))):
            return None
        head = getattr(st, 'iter', None) if isinstance(st, (ast.For, ast.AsyncFor)) else getattr(st, 'test', None) if isinstance(st, ast.If) else st
        if isinstance(st, (ast.While, ast.With, ast.AsyncWith, ast.Try, ast.Match, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) or call not in ast.walk(head):
            return None
        child = call
        for up in s.above(call):
            if isinstance(up, ast.Lambda) or isinstance(up, ast.BoolOp) and up.values[0] is not child or isinstance(up, ast.IfExp) and up.test is not child \
                    or isinstance(up, ast.Compare) and child is not up.left and child is not up.comparators[0] \
                    or isinstance(up, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)) and child is not up.generators[0]:
                return None
            if isinstance(up, ast.comprehension) and up.iter is not child:
                return None
            if up is st:
                break
            child = up
        a, b = s.span(call)
        late = {id(n) for u in s.above(call) if isinstance(u, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)) for n in ast.walk(u)}
        if any(isinstance(n, (ast.Call, ast.Await)) and n is not call and s.span(n)[0] < a and s.span(n)[1] <= a and id(n) not in late for n in ast.walk(head)):
            return None                                                                  # something else runs before it
        first = s.span(st)[0]
        row = s.starts[st.lineno - 1]
        pad, tail = s.text[row:first], s.line(st.end_lineno - 1)[s.span(st)[1] - s.starts[st.end_lineno - 1]:]
        if pad.strip() or isinstance(st, ast.If) and s.text.startswith('elif', first):
            return None
        refusal, bring = self.spell(s, 'Refusal')
        step = '\t' if '\t' in pad else '    '
        say = lambda name: f'return {name}' if then == 'it' else re.sub(rf'(?<![\w.]){was}(?!\w)', name, then) if was else then
        if not unpack and isinstance(st, ast.Assign) and st.value is call and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name) and not tail.split('#')[0].strip():
            name = st.targets[0].id
            place = s.starts[st.end_lineno] if st.end_lineno < len(s.starts) else len(s.text)
            lead = '' if not place or s.text[place - 1] == '\n' else '\n'
            return bring + [(place, place, f'{lead}{pad}if isinstance({name}, {refusal}):\n{pad}{step}{say(name)}\n')]
        got, used = 'got', {n.id for n in ast.walk(inside) if isinstance(n, ast.Name)} | {x.arg for x in ast.walk(inside) if isinstance(x, ast.arg)}
        while got in used:
            got += '_'
        text = f'{got} = {s.text[a:b]}\n{pad}if isinstance({got}, {refusal}):\n{pad}{step}{say(got)}\n{pad}'
        return bring + [(first, first, text), (a, b, got)]

    def looked_at(self, s, call):
        """True when the function already looks whether this answer is a refusal."""
        st = s.statement(call)
        if not isinstance(st, ast.Assign) or len(st.targets) != 1 or not isinstance(st.targets[0], ast.Name):
            return False
        name = st.targets[0].id
        return any(isinstance(n, ast.Call) and re.fullmatch('isinstance|_*is_?refusal', getattr(n.func, 'id', getattr(n.func, 'attr', '')).lower())
                   and n.args and isinstance(n.args[0], ast.Name) and n.args[0].id == name and 'efusal' in ast.unparse(n) for n in ast.walk(s.function(call) or s.tree))

    def own_ways(self, s, inside):
        """What this function already does on a refusal, at its other calls: [(the name it looks at, the last statement)]"""
        found = []
        for n in ast.walk(inside):
            test = n.test if isinstance(n, ast.If) else None
            if isinstance(test, ast.Call) and test.args and isinstance(test.args[0], ast.Name) and 'efusal' in ast.unparse(test) and isinstance(n.body[-1], (ast.Return, ast.Raise, ast.Continue, ast.Break)):
                found.append((test.args[0].id, n.body[-1]))
        return found

    def drops(self, s, inside):
        """True when the refusal is lost at the end of this function, and the function has no such way already."""
        return not any(isinstance(w, (ast.Return, ast.Continue)) and (getattr(w, 'value', None) is None or isinstance(w.value, ast.Constant) and w.value.value is None) for _, w in self.own_ways(s, inside))

    def widen(self, s, inside):
        """The declared answer of a function that now hands a refusal on."""
        told = inside.returns and s.code(inside.returns)
        if not told or re.search(r'\b(Refusal|Any|object)\b', told):
            return []
        name, bring = self.spell(s, 'Refusal')
        a, b = s.span(inside.returns)
        return bring + ([(b - 1, b - 1, f' | {name}')] if told[0] in '"\'' else [(b, b, f' | {name}')])

    def hand_on(self, s, inside, done=None, unpack=False):
        """Every reader of this function, and theirs, looks at the refusal first. -> ({file: edits}, ends) or None where one
        reader can't. ends: 'contract' where an operation gives the refusal out, 'own way' where the function that gets it
        drops refusals already, else the name of the function that would lose it."""
        done = set() if done is None else done
        if inside in done:
            return {}, set()
        done.add(inside)
        if inside.decorator_list or len(self.makers[inside.name]) > 1:
            return None
        edits, ends, calls = {s.name: self.widen(s, inside)}, set(), self.calls.get(inside.name, [])
        lose = lambda t, f: 'own way' if not self.drops(t, f) else f.name
        if inside.name in self.operations:
            ends.add('contract')
        elif inside.name in self.named or not calls:
            ends.add(lose(s, inside))
        for t, call in calls:
            reader, up = t.function(call), t.up.get(call)
            up = t.up.get(up) if isinstance(up, ast.Await) else up
            if reader is None:
                return None
            if reader is inside or self.looked_at(t, call) and not unpack:
                continue
            if isinstance(up, ast.Expr):                                                 # the answer is dropped here today
                ends.add(lose(s, inside))
                continue
            if not isinstance(up, ast.Return):
                new = self.look_first(t, call, unpack=unpack)
                if new is None:
                    return None
                edits.setdefault(t.name, []).extend(new)
            further = self.hand_on(t, reader, done)
            if further is None:
                return None
            for f, e in further[0].items():
                edits.setdefault(f, []).extend(e)
            ends |= further[1]
        return edits, ends

    def refused(self, node):
        """An expression that is a refusal and nothing else."""
        if not isinstance(node, ast.Call):
            return False
        name = getattr(node.func, 'id', getattr(node.func, 'attr', ''))
        if name == 'Refusal':
            return True
        made = self.maker(node)
        told = made and [r.value for r in ast.walk(made[1]) if isinstance(r, ast.Return)]
        return bool(told) and all(isinstance(v, ast.Call) and getattr(v.func, 'id', getattr(v.func, 'attr', '')) == 'Refusal' for v in told)

    def repairs(self, cause, reports):
        kind, s, node = cause
        out, first = [], reports[0]
        def add(change, edits, ends=(), hides=False, beside=None):
            edits = {f: sorted(set(e)) for f, e in edits.items() if e}
            if edits and not self.filled & set(edits) and all(edits != o['edits'] for o in out):
                out.append(dict(change=change, edits=edits, hides=hides, beside=beside, lost=sorted(set(ends) - {'contract', 'own way'})))
        words = first['words']
        wanted = re.findall(r'is not assignable to "(\w+)"', words)
        about_refusal = 'Refusal' in self.law['records'] and re.search(r'\bRefusal\b', words)
        if about_refusal and kind == 'maker':
            every = self.hand_on(s, node)
            if every:
                add(f'every reader of {node.name} looks at the refusal first and hands it on', *every)
            pairs = [(r.value, e) for r in ast.walk(node) if isinstance(r, ast.Return) and isinstance(r.value, ast.Tuple) for e in r.value.elts if self.refused(e)]
            if pairs:
                every = self.hand_on(s, node, unpack=True)
                if every:
                    alone = [(*s.span(t), s.code(e)) for t, e in pairs]
                    add(f'{node.name} returns its refusal alone, and every reader looks at it first and hands it on', {**every[0], s.name: every[0].get(s.name, []) + alone}, every[1])
        elif about_refusal and kind == 'call':
            inside, here = s.function(node), self.look_first(s, node)
            every = here and self.hand_on(s, inside)
            if every:
                asked = ast.unparse(node.func)
                best = f'look at the answer of {asked} first, on a refusal return the refusal'
                add(best, {**every[0], s.name: here + every[0].get(s.name, [])}, every[1])
                values = [r.value for r in ast.walk(inside) if isinstance(r, ast.Return) and s.function(r) is inside]
                plain = [v for v in values if isinstance(v, ast.Constant) or isinstance(v, (ast.List, ast.Tuple)) and not v.elts or isinstance(v, ast.Dict) and not v.keys]
                other = [('', 'return')] if all(v is None or isinstance(v, ast.Constant) and v.value is None for v in values) else [('', 'return ' + ast.unparse(v)) for v in plain]
                other += [(name, s.code(w)) for name, w in self.own_ways(s, inside)]
                loop = next((u for u in s.above(s.statement(node)) if isinstance(u, (ast.For, ast.While, ast.FunctionDef, ast.AsyncFunctionDef))), None)
                for name, then in dict.fromkeys(other + [('', 'continue')] * isinstance(loop, (ast.For, ast.While))):
                    new = self.look_first(s, node, then, name)
                    if new:
                        said = re.sub(rf'(?<![\w.]){name}(?!\w)', 'it', then) if name else then
                        add(f'look at the answer of {asked} first, on a refusal {said}', {s.name: new}, (), every[1] == {'contract'}, best)
        elif about_refusal and first['rule'] == 'reportReturnType' and s.function(node):
            add(f'declare that {s.function(node).name} may refuse', {s.name: self.widen(s, s.function(node))})
        if kind == 'spot' and wanted and wanted[-1] in self.law['enums']:
            members = self.law['enums'][wanted[-1]]
            name, bring = self.spell(s, wanted[-1])
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                for m in [members[node.value]] if node.value in members else members.values():
                    add(f'{s.code(node)} becomes {name}.{m}', {s.name: bring + [(*s.span(node), f'{name}.{m}')]})
            elif '"str" is not assignable' in words:
                add(f'{s.code(node)} becomes {name}({s.code(node)})', {s.name: bring + [(*s.span(node), f'{name}({s.code(node)})')]})
        missing = re.match(r'"(\w+)" is not defined', words)
        if missing and isinstance(node, ast.Name):
            if missing[1] in {*self.law['enums'], *self.law['records'], *self.law['ports']}:
                name, bring = self.spell(s, missing[1])
                add(f'bring in {missing[1]} from the contract', {s.name: bring + ([(*s.span(n), name) for n in ast.walk(s.tree) if isinstance(n, ast.Name) and n.id == missing[1]] if name != missing[1] else [])})
            else:
                scope = {n.id for x in [s.function(node) or s.tree] for n in ast.walk(x) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)} | {a.arg for a in ast.walk(s.function(node) or s.tree) if isinstance(a, ast.arg)}
                scope |= {getattr(n, 'name', '') for n in s.tree.body} | {(a.asname or a.name).split('.')[0] for n in s.tree.body if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names}
                scope |= {t.id for n in s.tree.body if isinstance(n, (ast.Assign, ast.AnnAssign)) for t in ast.walk(n) if isinstance(t, ast.Name) and isinstance(t.ctx, ast.Store)} | set(dir(builtins))
                for close in difflib.get_close_matches(missing[1], sorted(scope - {missing[1], ''}), 9, 0.7):
                    add(f'{missing[1]} becomes {close}', {s.name: [(*s.span(n), close) for n in ast.walk(s.function(node) or s.tree) if isinstance(n, ast.Name) and n.id == missing[1]]})
        lacks = re.search(r'attribute "(\w+)" for class "(type\[)?(\w+)', words)
        if kind != 'maker' and lacks and lacks[3] != 'Refusal' or lacks and kind == 'maker' and not about_refusal:
            b = self.sources[first['file']].at(first['end_line'], first['end_col'])
            names = self.law['enums'].get(lacks[3], {}).values() if lacks[2] else self.law['records'].get(lacks[3]) or self.law['ports'].get(lacks[3], {})
            for close in [n for n in names if snake(n) == snake(lacks[1])] or names:
                add(f'.{lacks[1]} becomes .{close}', {first['file']: [(b - len(lacks[1]), b, close)]})
        return out

    # ---- what the agent is shown ----

    def spot_text(self, cause, reports):
        kind, s, node = cause
        r = reports[0]
        s = self.sources[r['file']]
        at = s.expression(s.at(r['line'], r['col']), s.at(r['end_line'], r['end_col'])) or s.tree
        inside, st = s.function(at), s.statement(at)
        lines = lambda x, t=s: '\n'.join(f'{i:>5}  {t.line(i - 1).rstrip()}' for i in range(x.lineno, x.end_lineno + 1))
        whole = inside if inside and (inside.end_lineno - inside.lineno < 25 or st is None) else st
        used = {n.func.attr for n in ast.walk(whole or s.tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)}
        head = getattr(st, 'iter', None) or getattr(st, 'test', None) or st or s.tree
        feeds = [f'{t.name}, line {f.lineno}\n{lines(f, t)}' for n in ast.walk(head) if isinstance(n, ast.Call) for t, f in [self.maker(n) or (None, None)] if f and f is not inside]
        reads = [f'{t.name}, line {c.lineno}: {t.line(t.statement(c).lineno - 1).strip()}' for t, c in self.calls.get(inside.name, [])] if inside else []
        made = cause[1].statement(cause[2]) if kind == 'call' else None
        shown = lines(whole) if whole is not None else lines_of(s.text, r['line'])
        if made is not None and whole is st and made is not st and not made.lineno <= st.lineno <= made.end_lineno:
            shown = lines(made, cause[1]) + '\n' + shown
        return dict(spot=shown, used=used | ({inside.name} if inside else set()), feeds=list(dict.fromkeys(feeds)), reads=reads)

    def node_text(self, cause, reports):
        kind, s, node = cause
        touched = {}
        if kind == 'maker':
            touched[id(node)] = s, node
            for t, c in self.calls.get(node.name, []):
                if t.function(c):
                    touched[id(t.function(c))] = t, t.function(c)
        elif s.function(node) if node is not None else None:
            f = s.function(node)
            touched[id(f)] = s, f
            for t, c in self.calls.get(f.name, []):
                if t.function(c):
                    touched[id(t.function(c))] = t, t.function(c)
        lines = lambda t, x: f'{t.name}\n' + '\n'.join(f'{i:>5}  {t.line(i - 1).rstrip()}' for i in range(x.lineno, x.end_lineno + 1))
        used = {n.func.attr for t, f in touched.values() for n in ast.walk(f) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)}
        name = node.name if kind == 'maker' else getattr(s.function(node), 'name', 'top') if node is not None else 'top'
        return dict(node=[lines(t, f) for t, f in touched.values()], used=used, inside=[f.name for _, f in touched.values()], name=f'{s.name}/{name}',
                    cause=f'{s.name}, line {getattr(node, "lineno", 1)}: {(s.line(getattr(node, "lineno", 1) - 1)).strip()}')


def lines_of(text, line, around=3):
    rows = text.split('\n')
    return '\n'.join(f'{i:>5}  {rows[i - 1].rstrip()}' for i in range(max(1, line - around), min(len(rows), line + around) + 1))


def syntax_repairs(file, text, report):
    """One mark put in, taken out or exchanged on the line Python names or the one before it, where the file then reads.
    Where Python says which mark is missing, only that one is put in."""
    said = re.search(r"'([([{])' was never closed|expected '([^\w\s])'", report['words'])
    missing = said and (dict(zip('([{', ')]}')).get(said[1]) or said[2])
    rows, starts = text.split('\n'), [0]
    for r in rows:
        starts.append(starts[-1] + len(r) + 1)
    out, seen = [], set()
    for line in (report['line'], report['line'] - 1):
        if not 1 <= line <= len(rows):
            continue
        row, base = rows[line - 1], starts[line - 1]
        cuts = sorted({0, len(row), *(m.start() for m in re.finditer(r'\b|(?<=\W)|(?=\W)', row))})
        tries = [(i, i, m, f'put {m} in') for i in cuts for m in MARKS]
        tries += [(i, i + 1, '', f'take {c} out') for i, c in enumerate(row) if c in MARKS]
        tries += [(i, i + 1, m, f'{c} becomes {m}') for i, c in enumerate(row) if c in MARKS for m in MARKS if m != c]
        for a, b, new, how in tries:
            fixed = text[:base + a] + new + text[base + b:]
            try:
                shape = ast.dump(ast.parse(fixed))
                compile(fixed, file, 'exec', dont_inherit=True)
            except (SyntaxError, ValueError):
                continue
            if shape not in seen:
                seen.add(shape)
                out.append(dict(change=f'{file}, line {line}, column {a + 1}: {how}', edits={file: [(base + a, base + b, new)]}, hides=False))
    return [r for r in out if r['change'].endswith(f': put {missing} in')] or out


def meaning(text):
    """The same for two texts that run the same."""
    tree = ast.parse(text)
    for n in ast.walk(tree):
        if isinstance(n, ast.Return) and isinstance(n.value, ast.Constant) and n.value.value is None:
            n.value = None
    return ast.dump(tree)
