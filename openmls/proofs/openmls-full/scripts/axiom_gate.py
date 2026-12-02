#!/usr/bin/env python3
"""Axiom gate: `#print axioms` on the top theorems, fail on any axiom outside the allowlist.

Usage (from anywhere):
    python3 scripts/axiom_gate.py [--targets scripts/axiom_targets.txt] [--allow scripts/axiom_allowlist.txt]
        [--lean-dir lean] [--runner "<cmd prefix>"] [--keep]

targets file: `import <Module>` lines (the modules defining the theorems), then one fully
qualified theorem name per line (`#` comments). Example:
    import OpenmlsFull.Verification.Treemath
    openmls.binary_tree.array_representation.treemath.root.spec.proof

Allowlist (scripts/axiom_allowlist.txt): Lean core, the TrustBase axioms (T6), TlsCodec platform
axioms (T8). Added automatically: the opaque TYPE axioms (`axiom X ... : Type`) declared in
Assumptions/{Deps,MissingStdModels,DepsModels,TypesExternal}.lean (T3: a type with no
operations beyond the stubs/models is harmless). Lines `prefix:<p>` allow a name prefix.
Anything else (an `axiom` spec like CoreSpecs, `sorryAx`) makes the gate fail and is
reported per theorem. `--runner` is the command prefix that runs `lake env lean <file>` in
the lean dir (default `lake env lean`), e.g. to wrap it in a build lock.
Exit code 1 on a forbidden axiom or a Lean error.
"""
import os, re, sys, argparse, subprocess, tempfile, shlex
HERE = os.path.dirname(os.path.abspath(__file__)); P = os.path.dirname(HERE)

def read_list(path):
    out = []
    for l in open(path):
        l = l.split('#')[0].strip()
        if l: out.append(l)
    return out

def type_axioms():
    """Names of the opaque type axioms of the Assumptions files (namespace `openmls`)."""
    names = set()
    for f in ('Deps', 'MissingStdModels', 'DepsModels', 'TypesExternal'):
        p = os.path.join(P, 'Assumptions', f + '.lean')
        if not os.path.exists(p): continue
        txt = open(p).read()
        for m in re.finditer(r'(?ms)^axiom\s+(\S+)(.*?)(?=^\S|\Z)', txt):
            sig = ' '.join(m.group(2).split())
            if re.search(r': Type(?: _)?$', sig) or re.search(r': Type(?: _)? \)?$', sig):
                names.add(m.group(1))
    return names

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--targets', default=os.path.join(HERE, 'axiom_targets.txt'))
    ap.add_argument('--allow', default=os.path.join(HERE, 'axiom_allowlist.txt'))
    ap.add_argument('--lean-dir', default=os.path.join(P, 'lean'))
    ap.add_argument('--runner', default='lake env lean')
    ap.add_argument('--keep', action='store_true')
    a = ap.parse_args()
    lines = read_list(a.targets)
    imports = [l for l in lines if l.startswith('import ')]
    thms = [l for l in lines if not l.startswith('import ')]
    allow = set(); prefixes = []
    for l in read_list(a.allow):
        if l.startswith('prefix:'): prefixes.append(l[7:])
        else: allow.add(l)
    ta = type_axioms()
    def ok(ax):
        if ax in allow or any(ax.startswith(p) for p in prefixes): return True
        # type axioms are declared in `namespace openmls`
        return ax in ta or (ax.startswith('openmls.') and ax[8:] in ta)
    wd = tempfile.mkdtemp(prefix='axiomgate')
    src = os.path.join(wd, 'Gate.lean')
    with open(src, 'w') as f:
        f.write('import Lean\n' + '\n'.join(imports) + '\n')
        f.write('\n'.join(f'#print axioms {t}' for t in thms) + '\n')
    r = subprocess.run(shlex.split(a.runner) + [src], cwd=a.lean_dir, capture_output=True, text=True)
    out = r.stdout + r.stderr
    res = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[(.*?)\]|'([^']+)' does not depend on any axioms", out, re.S):
        if m.group(1): res[m.group(1)] = [x.strip() for x in m.group(2).replace('\n', ' ').split(',') if x.strip()]
        else: res[m.group(3)] = []
    if not res: print(out[:2000])
    errs = [l for l in out.split('\n') if 'error' in l.lower()]
    bad = 0
    for t in thms:
        key = next((k for k in res if k == t or k.endswith('.' + t) or t.endswith('.' + k)), None)
        if key is None: print('NO RESULT', t); bad += 1; continue
        forb = [x for x in res[key] if not ok(x)]
        print(('FAIL ' if forb else 'ok   ') + t + ('  forbidden: ' + ', '.join(forb) if forb else f'  ({len(res[key])} axioms, all allowed)'))
        bad += bool(forb)
    if errs: print('Lean errors:'); print('\n'.join(errs[:20])); bad += 1
    if not a.keep:
        for x in os.listdir(wd): os.remove(os.path.join(wd, x))
        os.rmdir(wd)
    print(f'{len(thms)} theorems, {bad} failing')
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
