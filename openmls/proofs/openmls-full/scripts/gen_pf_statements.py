#!/usr/bin/env python3
"""Generate the panic-freedom statements of every openmls function reachable
from a root (default: PublicGroup::validate_commit).

Output: lean/OpenmlsFull/Extraction/PanicFreedom.lean (generated, git-ignored
with the rest of lean/, NEVER edited by hand; this script is the source of truth).
For each reachable `def` of Extraction/Funs.lean returning `RustM _`:

    theorem <f>.pf (binders) :
      ⦃ ⌜ True ⌝ ⦄ f args ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by sorry

(binders copied verbatim from the def; callees come before callers).
Loop bodies, loops and closure methods are tagged by a comment.
The proofs live in Verification/** under the same name and statement
(`check_pf_statements.py` enforces it); a proof that needs extra hypotheses
lists them in scripts/pf_hypotheses.txt.

Usage (from anywhere):
    python3 scripts/gen_pf_statements.py [--root NAME[,NAME..]] [--out FILE]
        [--list]   # only print the reachable defs, in order
Regenerate after every extraction (the file is rewritten wholesale).
Build: `lake build OpenmlsFull.Extraction.PanicFreedom`.
"""
import os, re, sys, json, subprocess, tempfile, argparse

HERE = os.path.dirname(os.path.abspath(__file__))
P = os.path.dirname(HERE)
FUNS = os.path.join(P, 'lean/OpenmlsFull/Extraction/Funs.lean')
DEFAULT_ROOT = 'group.public_group.staged_commit.PublicGroup.validate_commit'
OUT = os.path.join(P, 'lean/OpenmlsFull/Extraction/PanicFreedom.lean')


def load_decls():
    """Run callgraph/parse.py in a scratch dir and load decls.json + reach.py."""
    wd = tempfile.mkdtemp(prefix='pfgen')
    subprocess.run([sys.executable, os.path.join(HERE, 'callgraph/parse.py')],
                   cwd=wd, check=True, stdout=subprocess.DEVNULL)
    cwd = os.getcwd(); os.chdir(wd)
    sys.path.insert(0, os.path.join(HERE, 'callgraph'))
    import reach
    os.chdir(cwd)
    return reach


def topo(reach, roots):
    """Reachable nodes, callees first (DFS post-order; cycles through
    instance structures are broken arbitrarily)."""
    seen, _ = reach.reach(roots)
    d = reach.d
    order, state = [], {}
    sys.setrecursionlimit(100000)
    def visit(n):
        if n in state: return
        state[n] = 1
        for r in sorted(reach.refs(n)):
            if r in seen: visit(r)
        order.append(n)
    for r in roots: visit(r)
    return order


def match_close(s, i):
    """s[i] opens a bracket: return the index just after its match."""
    pairs = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}
    depth = 0
    while i < len(s):
        c = s[i]
        if c in pairs: depth += 1
        elif c in ')}]⦄':
            depth -= 1
            if depth == 0: return i + 1
        i += 1
    raise ValueError('unbalanced')


def parse_sig(lines, ln):
    """Parse the signature of the `def` starting at 1-based line ln.
    Returns dict(name, binders=[(kind, names, text)], ret, header_end) where
    `header_end` is the index (in the joined text) of the top-level `:=`."""
    text = '\n'.join(lines[ln - 1: ln - 1 + 400])
    m = re.match(r'(?:@\[[^\]]*\]\s*)*def\s+(\S+)', text)
    name = m.group(1)
    i = m.end()
    binders = []
    while True:
        while text[i].isspace(): i += 1
        if text[i] in '({[':
            j = match_close(text, i)
            b = text[i:j]
            binders.append(b)
            i = j
        else: break
    assert text[i] == ':', (name, text[i:i + 40])
    k = text.index(':=', i)
    ret = ' '.join(text[i + 1:k].split())
    return dict(name=name, binders=binders, ret=ret, body=text[k + 2:])


def fix_binders(binders):
    """Return (text, call_args). Anonymous names `_` are renamed."""
    out, args, cnt = [], [], 0
    for b in binders:
        flat = ' '.join(b.split())
        open_, inner = flat[0], flat[1:-1]
        if open_ == '[':
            out.append(flat); continue
        names, _, ty = inner.partition(' : ')
        names = names.split()
        nn = []
        for x in names:
            if x == '_': cnt += 1; x = f'_arg{cnt}'
            nn.append(x)
        out.append(f'{open_}{" ".join(nn)} : {ty}{ {"(":")","{":"}"}[open_] }')
        if open_ == '(': args += nn
    return out, args


def collect(reach, roots):
    d = reach.d
    lines = open(FUNS).read().split('\n')
    order = topo(reach, roots)
    defs = []
    for n in order:
        x = d[n]
        if x['kind'] != 'funs:def': continue
        sig = parse_sig(lines, x['line'])
        if sig['name'] != n or not sig['ret'].startswith('RustM'): continue
        sig['attrs'] = x['attrs']
        sig['tag'] = tag(n, x['attrs'])
        defs.append(sig)
    return defs, order


def tag(n, attrs):
    if 'rust_loop_body' in attrs: return 'loop body'
    if 'rust_loop' in attrs: return 'loop'
    last = n.rsplit('.', 1)[-1]
    if '.closure' in n and last in ('call', 'call_mut', 'call_once'): return 'closure ' + last
    return ''


def stmt(s):
    binders, args = fix_binders(s['binders'])
    return binders, f"{s['name']}{''.join(' ' + a for a in args)}"


HEADER = '''-- GENERATED by scripts/gen_pf_statements.py from Extraction/Funs.lean. DO NOT EDIT.
-- Root(s): {roots}. Regenerate with `python3 scripts/gen_pf_statements.py`.
-- Panic freedom statements: `f args` returns `ok _` (no panic, no divergence).
-- The proofs are in Verification/** (see scripts/check_pf_statements.py).
module
public import Aeneas
public import CoreModels
public import OpenmlsFull.Extraction.Types
public import OpenmlsFull.Extraction.Funs
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
noncomputable section
namespace openmls

'''


def render(defs):
    out = []
    for s in defs:
        binders, call = stmt(s)
        bs = ''.join('\n  ' + b for b in binders)
        t = f"-- {s['tag']}\n" if s['tag'] else ''
        out.append(f"{t}theorem {s['name']}.pf{bs} :\n  ⦃ ⌜ True ⌝ ⦄\n  {call}\n  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by sorry\n")
    return '\n'.join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=DEFAULT_ROOT)
    ap.add_argument('--out', default=OUT)
    ap.add_argument('--list', action='store_true')
    a = ap.parse_args()
    roots = a.root.split(',')
    reach = load_decls()
    defs, order = collect(reach, roots)
    if a.list:
        for s in defs: print(s['name'])
        return
    with open(a.out, 'w') as f:
        f.write(HEADER.format(roots=', '.join(roots)))
        f.write(render(defs))
        f.write('\nend openmls\n')
    import collections
    c = collections.Counter(s['tag'] or 'plain' for s in defs)
    print(f'{len(order)} reachable decls, {len(defs)} RustM defs -> {a.out}', dict(c))


if __name__ == '__main__':
    main()
