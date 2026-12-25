// The Node half of typescript.py. One JSON request on stdin, one JSON answer on stdout.
// TYPESCRIPT names the installed `typescript` package. No model, and nothing about any app.
import fs from 'node:fs';
import path from 'node:path';
import { createRequire } from 'node:module';

const ts = createRequire(import.meta.url)(process.env.TYPESCRIPT || 'typescript');
const ask = JSON.parse(fs.readFileSync(0, 'utf8'));
const K = ts.SyntaxKind, ROOT = '/oracle', kept = new Map();
const options = { strict: true, noEmit: true, target: ts.ScriptTarget.ES2023, module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler,
  allowImportingTsExtensions: true, skipLibCheck: true, jsx: ts.JsxEmit.Preserve, types: [], lib: ['lib.es2023.d.ts', 'lib.dom.d.ts', 'lib.dom.iterable.d.ts'] };
const CONTRACT = 'contracts/index.ts';

const parse = (file, text) => ts.createSourceFile(`${ROOT}/${file}`, text, { languageVersion: ts.ScriptTarget.ES2023, jsDocParsingMode: ts.JSDocParsingMode.ParseNone }, true);
const points = (text, at) => at - (text.slice(0, at).match(/[\uD800-\uDBFF][\uDC00-\uDFFF]/g) || []).length;   // Python counts whole characters
const words = (m) => ts.flattenDiagnosticMessageText(m, ' ').replace(/\s+/g, ' ').trim();
const every = (node, see) => { see(node); node.forEachChild((c) => every(c, see)); };
const isFunction = (n) => ts.isFunctionLike(n) && n.body;
const nameOf = (f) => f?.name?.getText() ?? (f?.parent && (ts.isVariableDeclaration(f.parent) || ts.isPropertyAssignment(f.parent) || ts.isPropertyDeclaration(f.parent)) ? f.parent.name.getText() : '');
const inside = (n) => ts.findAncestor(n, isFunction);
const named = (n) => ts.findAncestor(n, (x) => isFunction(x) && nameOf(x)) ?? inside(n);

// ---- compile ----

function find(tree, file) {
  if (!file.startsWith(ROOT + '/')) return fs.existsSync(file) && fs.statSync(file).isFile() ? file : null;
  const rel = file.slice(ROOT.length + 1);
  if (rel in tree) return { text: tree[rel] };
  return ask.paths.map((p) => path.join(p, rel)).find((p) => fs.existsSync(p) && fs.statSync(p).isFile()) ?? null;
}

function program(tree, old) {
  const host = {
    fileExists: (f) => find(tree, f) !== null, readFile: (f) => { const at = find(tree, f); return at === null ? undefined : at.text ?? fs.readFileSync(at, 'utf8'); },
    directoryExists: (d) => !d.includes('node_modules') && (d === ROOT || d.startsWith(ROOT + '/') || fs.existsSync(d)), getDirectories: () => [],
    getSourceFile(f, how) {
      const at = find(tree, f);
      if (at === null) return undefined;
      const text = at.text ?? fs.readFileSync(at, 'utf8'), key = f + '\0' + text;
      if (!kept.has(key)) kept.set(key, ts.createSourceFile(f, text, how, true));
      return kept.get(key);
    },
    getDefaultLibFileName: (o) => path.join(path.dirname(ts.sys.getExecutingFilePath()), ts.getDefaultLibFileName(o)), getDefaultLibLocation: () => path.dirname(ts.sys.getExecutingFilePath()),
    writeFile() {}, getCurrentDirectory: () => ROOT, getCanonicalFileName: (f) => f, useCaseSensitiveFileNames: () => true, getNewLine: () => '\n',
  };
  return ts.createProgram({ rootNames: Object.keys(tree).map((f) => `${ROOT}/${f}`), options, host, oldProgram: old });
}

/** A feature's own test for a refusal says what it proves. Only a type, on the same line, and only in the copy the compiler reads. */
function opened(file, text) {
  const source = parse(file, text), moved = [];
  if (ask.law.records.Refusal) every(source, (n) => {
    if (isFunction(n) && /^_*isRefusal$/i.test(nameOf(n)) && n.type?.kind === K.BooleanKeyword && n.parameters[0]) {
      const rel = path.posix.relative(path.posix.dirname(file), CONTRACT);
      moved.push([n.type.getStart(), n.type.end, `${n.parameters[0].name.getText()} is import('${rel[0] === '.' ? rel : './' + rel}').Refusal`]);
    }
  });
  for (const [a, b, s] of moved.reverse()) text = text.slice(0, a) + s + text.slice(b);
  return [text, moved.map(([a, b, s]) => [a, s.length - (b - a)]).reverse()];
}

function report(d, original, moved) {
  const back = (at) => moved.reduce((p, [a, more]) => (p > a ? Math.max(a, p - more) : p), at);
  const source = original, a = back(d.start), b = back(d.start + d.length), from = source.getLineAndCharacterOfPosition(a), to = source.getLineAndCharacterOfPosition(b);
  let at = null;
  every(source, (n) => { if (isFunction(n) && n.getStart() <= a && a < n.end && nameOf(n)) at = nameOf(n); });
  return { file: source.fileName.slice(ROOT.length + 1), line: from.line + 1, col: from.character, end_line: to.line + 1, end_col: to.character, from: a, to: b,
    rule: d.code < 2000 ? 'syntax' : 'TS' + d.code, words: words(d.messageText), inside: at ?? '' };
}

function compile() {
  let old;
  return Object.fromEntries(Object.entries(ask.trees).map(([name, tree]) => {
    const open = Object.fromEntries(Object.entries(tree).map(([f, t]) => [f, opened(f, t)]));
    old = program(Object.fromEntries(Object.entries(open).map(([f, [t]]) => [f, t])), old);
    const found = Object.keys(tree).flatMap((f) => {
      const source = old.getSourceFile(`${ROOT}/${f}`);
      const all = old.getSyntacticDiagnostics(source);
      return (all.length ? all : old.getSemanticDiagnostics(source)).filter((d) => d.category === ts.DiagnosticCategory.Error).map((d) => report(d, parse(f, tree[f]), open[f][1]));
    });
    return [name, found];
  }));
}

// ---- syntax ----

const unread = (file, text) => {
  const d = parse(file, text).parseDiagnostics?.[0];
  return d ? [report(d, parse(file, text), [])] : [];
};

function syntax() {
  const { file, text, report: r } = ask, marks = [...'()[]{},:;'], out = [], seen = new Set(), rows = text.split('\n');
  for (const line of [r.line, r.line - 1]) {
    if (line < 1 || line > rows.length) continue;
    const row = rows[line - 1], base = rows.slice(0, line - 1).reduce((n, x) => n + x.length + 1, 0);
    const cuts = [...new Set([0, row.length, ...[...row.matchAll(/\b|(?<=\W)|(?=\W)/g)].map((m) => m.index)])];
    const tries = [...cuts.flatMap((i) => marks.map((m) => [i, i, m, `put ${m} in`])),
      ...[...row].flatMap((c, i) => (marks.includes(c) ? [[i, i + 1, '', `take ${c} out`], ...marks.filter((m) => m !== c).map((m) => [i, i + 1, m, `${c} becomes ${m}`])] : []))];
    for (const [a, b, add, how] of tries) {
      const fixed = text.slice(0, base + a) + add + text.slice(base + b), source = parse(file, fixed);
      if (source.parseDiagnostics.length) continue;
      let shape = '';
      every(source, (n) => { shape += n.kind + (n.getChildCount() ? '(' : n.getText()) + ' '; });
      if (seen.has(shape)) continue;
      seen.add(shape);
      out.push({ change: `${file}, line ${line}, column ${a + 1}: ${how}`, edits: { [file]: [[points(text, base + a), points(text, base + b), add]] }, hides: false });
    }
  }
  const missing = /^'([^\w\s])' expected/.exec(r.words), only = missing ? out.filter((x) => x.change.endsWith(`: put ${missing[1]} in`)) : [];
  return only.length ? only : out;                                 // where the compiler says which mark is missing, only that one
}

// ---- causes and repairs ----

function read() {
  const tree = ask.files, prog = program(tree), check = prog.getTypeChecker(), law = ask.law, filled = new Set(ask.filled);
  const sources = Object.fromEntries(Object.keys(tree).map((f) => [f, prog.getSourceFile(`${ROOT}/${f}`)]));
  const rel = (n) => n.getSourceFile().fileName.slice(ROOT.length + 1);
  const operations = ask.operations, calls = new Map(), passed = new Set();
  const plain = (n) => { while (n && (ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n) || ts.isSatisfiesExpression(n) || ts.isAwaitExpression(n))) n = n.expression; return n; };
  const symbol = (n) => { let s = check.getSymbolAtLocation(n); if (s && s.flags & ts.SymbolFlags.Alias) s = check.getAliasedSymbol(s); return s; };
  const maker = (expression) => {
    const d = symbol(ts.isPropertyAccessExpression(expression) ? expression.name : expression)?.valueDeclaration;
    const f = d && (isFunction(d) ? d : d.initializer && isFunction(d.initializer) ? d.initializer : null);
    return f && rel(f) in tree ? f : null;
  };
  for (const s of Object.values(sources)) every(s, (n) => {
    if (ts.isCallExpression(n)) { const f = maker(n.expression); if (f) calls.set(f, [...(calls.get(f) ?? []), n]); }
    else if (ts.isIdentifier(n) && !(ts.isCallExpression(n.parent) && n.parent.expression === n) && !(ts.isPropertyAccessExpression(n.parent) && ts.isCallExpression(n.parent.parent) && n.parent.parent.expression === n.parent)
      && !ts.isDeclaration(n.parent) && !ts.isImportSpecifier(n.parent)) { const f = maker(n); if (f) passed.add(f); }
  });

  const imports = (source) => source.statements.filter((s) => ts.isImportDeclaration(s) && s.moduleSpecifier.text.endsWith(CONTRACT));
  function spell(source, name, asType) {
    for (const s of source.statements) if (ts.isFunctionDeclaration(s) && s.name && name === 'isRefusal' && /^_*isRefusal$/i.test(s.name.text)) return [s.name.text, []];
    for (const s of imports(source)) for (const e of s.importClause?.namedBindings?.elements ?? []) {
      if ((e.propertyName ?? e.name).text === name && (asType || !(e.isTypeOnly || s.importClause.isTypeOnly))) return [e.name.text, []];
    }
    const home = path.posix.relative(path.posix.dirname(rel(source)), CONTRACT);
    const from = imports(source)[0]?.moduleSpecifier.text ?? (home[0] === '.' ? home : './' + home);
    return [name, [[rel(source), 0, 0, `import ${asType ? 'type ' : ''}{ ${name} } from '${from}';\n`]]];
  }

  function lookFirst(call, then, was = '') {
    const say = (name) => (then === null ? `return ${name};` : (was ? then.replace(new RegExp(`(?<![\\w.$])${was}(?![\\w$])`, 'g'), name) : then));
    const f = inside(call), source = call.getSourceFile();
    if (!f || !ask.tests_refusal || then === null && (ts.isConstructorDeclaration(f) || f.asteriskToken)) return null;
    if (ts.isAwaitExpression(call.parent)) call = call.parent;
    const st = ts.findAncestor(call, ts.isStatement);
    if (!st || inside(st) !== f || !(ts.isBlock(st.parent) || ts.isSourceFile(st.parent) || ts.isCaseOrDefaultClause(st.parent))) return null;
    const head = ts.isVariableStatement(st) || ts.isExpressionStatement(st) || ts.isReturnStatement(st) ? st : ts.isIfStatement(st) || ts.isForOfStatement(st) || ts.isForInStatement(st) ? st.expression : null;
    if (!head || !ts.findAncestor(call, (n) => n === head)) return null;
    for (let child = call, up = call.parent; child !== st; child = up, up = up.parent) {
      if (ts.isBinaryExpression(up) && /^(\?\?|\|\||&&)$/.test(up.operatorToken.getText()) && up.left !== child || ts.isConditionalExpression(up) && up.condition !== child) return null;
      if (up === st) break;
    }
    let before = false;
    every(head, (n) => { if ((ts.isCallExpression(n) || ts.isNewExpression(n)) && n.end <= call.getStart() && !ts.findAncestor(n, (x) => x !== f && isFunction(x) && x.pos >= head.pos && x.end <= head.end)) before = true; });
    if (before) return null;
    const [is, bring] = spell(source, 'isRefusal', false), file = rel(source), text = source.text, start = st.getStart();
    const pad = text.slice(text.lastIndexOf('\n', start - 1) + 1, start);
    const gap = pad.trim() ? ' ' : `\n${pad}`;
    const only = ts.isVariableStatement(st) && st.declarationList.declarations.length === 1 && st.declarationList.declarations[0];
    if (only && only.initializer === call && ts.isIdentifier(only.name) && !only.type)
      return [...bring, [file, st.end, st.end, `${gap}if (${is}(${only.name.text})) ${say(only.name.text)}`]];
    const used = new Set();
    every(f, (n) => { if (ts.isIdentifier(n)) used.add(n.text); });
    let got = 'got';
    while (used.has(got)) got += '_';
    return [...bring, [file, start, start, `const ${got} = ${call.getText()};${gap}if (${is}(${got})) ${say(got)}${gap}`], [file, call.getStart(), call.end, got]];
  }

  const lookedAt = (call) => {
    if (ts.isAwaitExpression(call.parent)) call = call.parent;
    const d = call.parent;
    if (!ts.isVariableDeclaration(d) || !ts.isIdentifier(d.name)) return false;
    let seen = false;
    every(inside(call) ?? call.getSourceFile(), (n) => { if (ts.isCallExpression(n) && /isRefusal$/i.test(n.expression.getText()) && n.arguments[0]?.getText() === d.name.text) seen = true; });
    return seen;
  };
  function widen(f) {
    const type = f.type, told = type?.getText();
    if (!told || /\b(Refusal|any|unknown)\b/.test(told)) return [];
    const [name, bring] = spell(f.getSourceFile(), 'Refusal', true), promise = ts.isTypeReferenceNode(type) && type.typeName.getText() === 'Promise' && type.typeArguments?.length === 1;
    const at = promise ? type.typeArguments[0].end : type.end;
    return [...bring, [rel(f), at, at, ` | ${name}`]];
  }
  /** What this function already does on a refusal, at its other calls: [the name it looks at, the last statement]. */
  function ownWays(f) {
    const found = [];
    every(f.body, (n) => {
      if (!ts.isIfStatement(n) || inside(n) !== f || !ts.isCallExpression(n.expression) || !/isRefusal$/i.test(n.expression.expression.getText()) || !ts.isIdentifier(n.expression.arguments[0] ?? n)) return;
      const last = ts.isBlock(n.thenStatement) ? n.thenStatement.statements.at(-1) : n.thenStatement;
      if (last && (ts.isReturnStatement(last) || ts.isContinueStatement(last) || ts.isThrowStatement(last) || ts.isBreakStatement(last))) found.push([n.expression.arguments[0].text, last.getText().replace(/;?$/, ';')]);
    });
    return found;
  }
  const lose = (f) => (ownWays(f).some(([, w]) => /^(return( null| undefined)?|continue);$/.test(w)) ? 'own way' : nameOf(f) || nameOf(named(f)) || 'top');
  function handOn(f, done = new Set()) {
    if (done.has(f)) return [[], new Set()];
    done.add(f);
    const edits = widen(f), ends = new Set(), at = calls.get(f) ?? [];
    if (nameOf(f) in operations) ends.add('contract');
    else if (passed.has(f) || !at.length) ends.add(lose(f));
    for (const call of at) {
      const reader = inside(call), outer = ts.isAwaitExpression(call.parent) ? call.parent : call;
      if (!reader) return null;
      if (reader === f || lookedAt(call)) continue;
      if (ts.isExpressionStatement(outer.parent) || ts.isVoidExpression(outer.parent)) { ends.add(lose(f)); continue; }
      if (!ts.isReturnStatement(outer.parent) && reader.body !== outer) {
        const more = lookFirst(call, null);
        if (!more) return null;
        edits.push(...more);
      }
      const further = handOn(reader, done);
      if (!further) return null;
      edits.push(...further[0]);
      for (const e of further[1]) ends.add(e);
    }
    return [edits, ends];
  }

  function start(r) {
    const s = sources[r.file];
    let node = null;
    every(s, (n) => { if (n.getStart() <= r.from && r.to <= n.end && !(node && node.getStart() === n.getStart() && node.end === n.end)) node = n; });
    const up = node?.parent;
    if (up && ts.isPropertyAccessExpression(up) && up.name === node && /^TS(2339|2551)$/.test(r.rule)) return up.expression;
    if (up && (ts.isVariableDeclaration(up) || ts.isPropertyAssignment(up)) && up.name === node) return up.initializer ?? node;
    if (up && ts.isBinaryExpression(up) && up.left === node && up.operatorToken.kind === K.EqualsToken) return up.right;
    if (node && ts.isReturnStatement(node)) node = node.expression ?? node;
    if (node && ts.isElementAccessExpression(node) && r.rule === 'TS7053') return node.expression;
    return node;
  }
  function madeBy(node, seen = new Set()) {
    while (node && !seen.has(node)) {
      seen.add(node);
      node = plain(node);
      if (ts.isCallExpression(node)) {
        const f = maker(node.expression);
        if (f) return ['maker', f];
        if (ts.isPropertyAccessExpression(node.expression) && ask.handed.includes(node.expression.name.text)) return ['call', node];
        for (const a of node.arguments) { const m = madeBy(a, seen); if (m) return m; }
        return null;
      }
      if (ts.isBinaryExpression(node) && /^(\?\?|\|\|)$/.test(node.operatorToken.getText())) node = node.left;
      else if (ts.isIdentifier(node)) node = symbol(node)?.valueDeclaration?.initializer;
      else return null;
    }
    return null;
  }
  const cause = (r) => madeBy(start(r)) ?? ['spot', start(r) ?? sources[r.file]];

  function repairs([kind, node], reports) {
    const out = [], r = reports[0], s = sources[r.file];
    const add = (change, list, ends = [], hides = false, beside = null) => {
      const edits = {};
      for (const [f, a, b, x] of list) { const one = [points(sources[f].text, a), points(sources[f].text, b), x]; (edits[f] ??= []).some((e) => String(e) === String(one)) || edits[f].push(one); }
      if (list.length && !Object.keys(edits).some((f) => filled.has(f)) && !out.some((o) => JSON.stringify(o.edits) === JSON.stringify(edits))) out.push({ change, edits, hides, beside, lost: [...ends].filter((e) => e !== 'contract' && e !== 'own way') });
    };
    if (/\bRefusal\b/.test(r.words) && law.records.Refusal) {
      if (kind === 'maker') { const all = handOn(node); if (all) add(`every reader of ${nameOf(node)} looks at the refusal first and hands it on`, ...all); }
      if (kind === 'call') {
        const f = inside(node), here = lookFirst(node, null), all = here && handOn(f), asked = node.expression.getText();
        if (all) {
          const best = `look at the answer of ${asked} first, on a refusal return the refusal`, values = [];
          add(best, [...here, ...all[0]], all[1]);
          every(f, (n) => { if (ts.isReturnStatement(n) && inside(n) === f) values.push(n.expression?.getText() ?? ''); });
          const flat = [...new Set(values)].filter((v) => /^(null|undefined|true|false|''|""|\[\]|\{\}|-?\d+)$/.test(v));
          const other = [...(values.every((v) => v === '') ? ['return;'] : flat.map((v) => `return ${v};`)).map((w) => ['', w]), ...ownWays(f)];
          const loop = ts.findAncestor(ts.findAncestor(node, ts.isStatement).parent, (n) => isFunction(n) || ts.isIterationStatement(n, false));
          if (loop && !isFunction(loop)) other.push(['', 'continue;']);
          for (const [was, then] of other) {
            const list = lookFirst(node, then, was);
            if (list) add(`look at the answer of ${asked} first, on a refusal ${was ? then.replace(new RegExp(`(?<![\\w.$])${was}(?![\\w$])`, 'g'), 'it') : then}`, list, [], [...all[1]].join() === 'contract', best);
          }
        }
      }
    }
    const kinds = Object.entries(law.enums).find(([n]) => new RegExp(`is not assignable to (parameter of )?type '${n}'`).test(r.words));
    const text = node && plain(node);
    if (kind === 'spot' && kinds && ts.isStringLiteral(text)) for (const m of kinds[1]) add(`${text.getText()} becomes '${m}'`, [[r.file, text.getStart(), text.end, `'${m}'`]]);
    const lost = /^Cannot find name '(\w+)'/.exec(r.words), meant = /Did you mean '(\w+)'/.exec(r.words);
    if (lost && (lost[1] in law.records || lost[1] in law.enums || lost[1] in law.ports)) add(`bring in ${lost[1]} from the contract`, spell(s, lost[1], true)[1]);
    else if (lost?.[1] === 'isRefusal' && ask.tests_refusal) add('bring in isRefusal from the contract', spell(s, 'isRefusal', false)[1]);
    else if (meant) add(`${s.text.slice(r.from, r.to)} becomes ${meant[1]}`, [[r.file, r.from, r.to, meant[1]]]);
    const lacks = /^Property '(\w+)' does not exist on type '(\w+)'/.exec(r.words);
    if (lacks && lacks[2] !== 'Refusal') for (const field of law.records[lacks[2]] ?? Object.keys(law.ports[lacks[2]] ?? {})) add(`.${lacks[1]} becomes .${field}`, [[r.file, r.from, r.to, field]]);
    return out;
  }

  const lines = (n) => { const s = n.getSourceFile(), a = s.getLineAndCharacterOfPosition(n.getStart()).line, b = s.getLineAndCharacterOfPosition(n.end).line, rows = s.text.split('\n');
    return rows.slice(a, b + 1).map((x, i) => `${String(a + i + 1).padStart(5)}  ${x.trimEnd()}`).join('\n'); };
  const at = (n) => n.getSourceFile().getLineAndCharacterOfPosition(n.getStart()).line + 1;
  const row = (n) => n.getSourceFile().text.split('\n')[at(n) - 1].trim();
  const used = (nodes) => { const u = new Set(); for (const x of nodes) every(x, (n) => { if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) u.add(n.expression.name.text); }); return [...u]; };
  const found = new Map();
  for (const r of ask.reports) {
    const c = cause(r), key = `${c[0]} ${rel(c[1])} ${c[1].pos}`;
    if (!found.has(key)) found.set(key, { cause: c, reports: [] });
    found.get(key).reports.push(r);
  }
  return [...found.values()].map(({ cause: c, reports }) => {
    const [kind, node] = c, s = sources[reports[0].file], here = start(reports[0]) ?? s, f = named(here), st = ts.findAncestor(here, ts.isStatement) ?? here;
    const whole = f && lines(f).split('\n').length < 26 ? f : st;
    const feeds = [], made = kind === 'call' && whole === st ? ts.findAncestor(node, ts.isStatement) : null;
    const shown = (made && made !== st && !(made.pos <= st.pos && st.end <= made.end) ? lines(made) + '\n' : '') + lines(whole);
    every(st, (n) => { if (ts.isCallExpression(n) && !ts.isExpressionStatement(n.parent)) { const m = maker(n.expression); if (m && m !== f) feeds.push(`${rel(m)}, line ${at(m)}\n${lines(m)}`); } });
    const base = kind === 'maker' ? node : named(node), touched = base ? [...new Set([base, ...(calls.get(base) ?? []).map(named).filter(Boolean)])] : [st];
    return { reports, tries: repairs(c, reports),
      spot: { spot: shown, used: [...used([whole]), nameOf(f)], feeds: [...new Set(feeds)], reads: (f && calls.get(f) || []).map((n) => `${rel(n)}, line ${at(n)}: ${row(n)}`) },
      node: { node: touched.map((x) => `${rel(x)}\n${lines(x)}`), used: used(touched), inside: touched.map(nameOf), name: `${rel(node)}/${nameOf(base) || 'top'}`, cause: `${rel(node)}, line ${at(node)}: ${row(node)}` } };
  });
}

/** The contract as the checker needs it: kinds, records with their fields, ports with their operations. */
function contract() {
  const s = parse(CONTRACT, ask.text), enums = {}, records = {}, ports = {};
  for (const n of s.statements) {
    if (ts.isTypeAliasDeclaration(n) && ts.isUnionTypeNode(n.type) && n.type.types.every((t) => ts.isLiteralTypeNode(t))) enums[n.name.text] = n.type.types.map((t) => t.literal.text);
    if (ts.isInterfaceDeclaration(n)) {
      const does = n.members.filter(ts.isMethodSignature);
      if (does.length) ports[n.name.text] = Object.fromEntries(does.map((m) => [m.name.getText(), m.getText().replace(/;$/, '')]));
      else records[n.name.text] = n.members.map((m) => m.name.getText());
    }
  }
  return { enums, records, ports, tests_refusal: /export function isRefusal\b/.test(ask.text) };
}

const does = { compile, syntax, read, contract, unread: () => Object.entries(ask.files).flatMap(([f, t]) => unread(f, t)) };
process.stdout.write(JSON.stringify(does[ask.do]()));
