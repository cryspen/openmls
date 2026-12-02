#!/usr/bin/env python3
"""Coverage of the openmls-full extraction, per openmls module.

Usage: coverage.py [<lean dir>] [--markdown]   (default: ../lean)

Reads the aeneas output of `cargo hax extract openmls-full`:

- `OpenmlsFull/Extraction/Funs.lean`: the functions (and constants) aeneas
  translated with a body, one `def` each: "with body". The auxiliary
  definitions (one per loop and loop body, the `call*` methods of closures)
  and the trait impl records (`impl_def`) are counted separately.
- `OpenmlsFull/Extraction/FunsExternal_Template.lean`: the openmls functions
  extracted with their signature only (an axiom each). They are classified
  by the Rust item named in their doc comment:
  - `Debug` / `Display` impls (made opaque by hax),
  - serde `Serialize` / `Deserialize` impls and `Error::source` of the error
    enums (`opaque` in `hax.toml`): "opaque by design";
  - the other entries of the `opaque` list of the scenario in `hax.toml`;
  - the rest: trait impl methods that aeneas does not translate because they
    sit in a cycle of mutually recursive functions and trait impls
    ("cycle-broken").

The module of a declaration is the first path segment after `openmls::`
(from the doc comment, else from the Lean name).
"""
import os, re, sys, collections

here = os.path.dirname(os.path.abspath(__file__))
args = [a for a in sys.argv[1:] if not a.startswith('--')]
markdown = '--markdown' in sys.argv
lean = args[0] if args else os.path.join(here, '..', 'lean')
ext = os.path.join(lean, 'OpenmlsFull', 'Extraction')
hax_toml = os.path.join(here, '..', '..', '..', '..', 'hax.toml')

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(def|impl_def|axiom|opaque)\b\s*([^\s({:]*)')


def split_path(p):
    """`a::{impl X for b::C}::f` -> ['a', '{impl X for b::C}', 'f']."""
    out, cur, depth = [], '', 0
    i = 0
    while i < len(p):
        c = p[i]
        if c == '{': depth += 1
        elif c == '}': depth -= 1
        if depth == 0 and p.startswith('::', i):
            out.append(cur); cur = ''; i += 2; continue
        cur += c; i += 1
    out.append(cur)
    return out


def decls(path):
    """(keyword, Lean name, Rust path or None, is a loop) of the top-level
    declarations."""
    lines = open(path, encoding='utf-8', errors='replace').read().split('\n')
    res, doc, loop = [], None, False
    for k, l in enumerate(lines):
        m = re.match(r'/-- (?:Trait implementation: )?\[(.*)', l)
        if m:
            s = m.group(1)
            # the path ends at the `]` that closes the leading `[` (paths contain `[` in generics)
            depth, end = 1, len(s)
            for i, c in enumerate(s):
                if c == '[': depth += 1
                elif c == ']':
                    depth -= 1
                    if depth == 0: end = i; break
            doc = s[:end]
            loop = s[end + 1:].lstrip(':').strip().startswith('loop')
            continue
        m = DECL.match(l)
        if m:
            name = m.group(2) or lines[k + 1].split()[0]   # name on the next line
            res.append((m.group(1), name, doc, loop))
            doc, loop = None, False
    return res


def configured_opaque():
    """The `opaque` patterns of the openmls-full scenario in hax.toml."""
    try:
        s = open(hax_toml).read()
    except OSError:
        return []
    m = re.search(r'\[scenario\.openmls-full\].*?^opaque\s*=\s*\[(.*?)^\]', s, re.S | re.M)
    if not m:
        return []
    return re.findall(r'^\s*"([^"]+)"', m.group(1), re.M)


def matches(pattern, path):
    p, q = split_path(pattern), split_path(path)
    if len(p) != len(q):
        return False
    for a, b in zip(p, q):
        if a == '_':
            continue
        if a.startswith('{impl ') and b.startswith('{impl '):
            # `{impl Trait for _}`: compare the trait path, ignoring generics
            ta = re.match(r'\{impl ([\w:]+)', a).group(1)
            tb = re.match(r'\{impl ([\w:]+)', b).group(1)
            if ta != tb:
                return False
            continue
        if a != b:
            return False
    return True


def module(lean_name, rust):
    if rust and rust.startswith('openmls::'):
        return split_path(rust)[1]
    return lean_name.split('.')[0]


CATS = ['fmt', 'serde', 'source', 'opaque', 'cycle']
HEAD = {'fmt': 'Debug/Display', 'serde': 'serde', 'source': 'Error::source',
        'opaque': 'other opaque', 'cycle': 'cycle-broken'}


def classify(rust, opaque_patterns):
    if re.search(r'\{impl core::fmt::(Debug|Display) for', rust):
        return 'fmt'
    if re.search(r'\{impl serde_core::(ser::Serialize|de::Deserialize)', rust):
        return 'serde'
    if re.search(r'\{impl core::error::Error for', rust) and rust.endswith('::source'):
        return 'source'
    if any(matches(p, rust) for p in opaque_patterns):
        return 'opaque'
    return 'cycle'


def main():
    funs = os.path.join(ext, 'Funs.lean')
    tmpl = os.path.join(ext, 'FunsExternal_Template.lean')
    for f in (funs, tmpl):
        if not os.path.exists(f):
            sys.exit(f'error: {f} missing; run `cargo hax extract openmls-full` first')
    body, aux = collections.Counter(), collections.Counter()
    for kind, name, rust, loop in decls(funs):
        if kind == 'impl_def':
            aux['trait impls'] += 1
        elif kind != 'def':
            continue
        elif loop:
            aux['loops and loop bodies'] += 1
        elif '.closure' in name:
            aux['closures'] += 1
        else:
            body[module(name, rust)] += 1
    patterns = configured_opaque()
    nobody = collections.defaultdict(collections.Counter)
    listed = collections.defaultdict(list)
    for kind, name, rust, _ in decls(tmpl):
        if kind not in ('axiom', 'opaque') or not rust or not rust.startswith('openmls::'):
            continue
        c = classify(rust, patterns)
        nobody[module(name, rust)][c] += 1
        if c in ('opaque', 'cycle'):
            listed[c].append(rust)

    mods = sorted(set(body) | set(nobody))
    rows, tot = [], collections.Counter()
    for m in mods:
        r = {'module': m, 'body': body[m], **{c: nobody[m][c] for c in CATS}}
        r['total'] = r['body'] + sum(r[c] for c in CATS)
        rows.append(r)
        for k in ['body', 'total'] + CATS:
            tot[k] += r[k]
    rows.append({'module': 'total', **tot})

    cols = ['module', 'total', 'body'] + CATS
    names = {'module': 'module', 'total': 'functions', 'body': 'with body', **HEAD}

    def pct(r):
        return f"{100 * r['body'] / r['total']:.1f}%" if r['total'] else '-'

    if markdown:
        print('| ' + ' | '.join(names[c] for c in cols) + ' | % with body |')
        print('|' + '---|' * (len(cols) + 1))
        for r in rows:
            b = '**' if r['module'] == 'total' else ''
            print('| ' + ' | '.join(f"{b}{r[c]}{b}" for c in cols) + f' | {b}{pct(r)}{b} |')
    else:
        w = [max(len(names[c]), *(len(str(r[c])) for r in rows)) for c in cols]
        print('  '.join(names[c].ljust(w[i]) if i == 0 else names[c].rjust(w[i])
                        for i, c in enumerate(cols)) + '  % with body')
        for r in rows:
            print('  '.join(str(r[c]).ljust(w[i]) if i == 0 else str(r[c]).rjust(w[i])
                            for i, c in enumerate(cols)) + '  ' + pct(r).rjust(11))
    design = tot['fmt'] + tot['serde'] + tot['source']
    print(f"\n{tot['total']} functions, {tot['body']} with body ({pct(tot)}); "
          f"without body: {design} opaque by design (Debug/Display {tot['fmt']}, "
          f"serde {tot['serde']}, Error::source {tot['source']}), "
          f"{tot['opaque']} other opaque (hax.toml), {tot['cycle']} cycle-broken")
    print('Not counted above (auxiliary definitions of Funs.lean): ' +
          ', '.join(f'{v} {k}' for k, v in sorted(aux.items())))
    for c in ('opaque', 'cycle'):
        for p in sorted(listed[c]):
            print(f'  {HEAD[c]}: {p}')


if __name__ == '__main__':
    main()
