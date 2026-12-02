#!/usr/bin/env python3
"""Check the handwritten panic-freedom proofs against the generated statements.

Generated: `theorem <f>.pf ...` in lean/OpenmlsFull/Extraction/PanicFreedom.lean
(gen_pf_statements.py). Handwritten: every `theorem <f>.pf` in Verification/**.lean.
A proof matches if its statement is identical up to whitespace, or if it
only adds binders listed for <f> in scripts/pf_hypotheses.txt, inserted
right after the generated binders (i.e. before the `:` of the statement).

pf_hypotheses.txt: one line per function, `#` comments allowed:
    <f> :: <extra binders, exactly as written in the proof>
e.g.  group.foo.bar :: (hhash : CryptoHashTotal inst crypto)
Every hypothesis must be defined in Assumptions/TrustBase.lean (or be a
precondition about the input, reviewed in the same line); the line is the audit
trail. Several lines for one function are concatenated.

Usage (from anywhere): python3 scripts/check_pf_statements.py [--quiet]
Prints proved / missing / differing counts; exit 1 if any proof differs.
"missing" (no proof yet) is not an error: it is the work left.
"""
import re, sys, glob, os, collections
HERE = os.path.dirname(os.path.abspath(__file__)); P = os.path.dirname(HERE)
quiet = '--quiet' in sys.argv

def stmts(text):
    out = {}
    for m in re.finditer(r'(?ms)^(?:@\[[^\]]*\]\s*)?theorem\s+([\w.\']+\.pf)\b(.*?):=', text):
        out[m.group(1)] = ' '.join(m.group(2).split())
    return out

gen = stmts(open(os.path.join(P, 'lean/OpenmlsFull/Extraction/PanicFreedom.lean')).read())
mine = {}
for f in glob.glob(os.path.join(P, 'Verification/**/*.lean'), recursive=True):
    mine.update(stmts(open(f).read()))
hyp = collections.defaultdict(str)
hf = os.path.join(HERE, 'pf_hypotheses.txt')
if os.path.exists(hf):
    for l in open(hf):
        l = l.split('#')[0].strip()
        if '::' in l:
            n, h = l.split('::', 1)
            hyp[n.strip() + '.pf'] += ' ' + ' '.join(h.split())

def split(s):
    i = s.rfind(' : ⦃')
    return (s[:i], s[i:]) if i >= 0 else (s, '')

proved = missing = bad = extra = 0
for n, s in gen.items():
    if n not in mine: missing += 1; continue
    m = mine[n]
    if m == s: proved += 1; continue
    b, r = split(s)
    if hyp.get(n) and ' '.join((b + hyp[n] + r).split()) == m:
        proved += 1; extra += 1; continue
    bad += 1; print('DIFFERS', n)
    if not quiet:
        print('  generated:', s); print('  proof:    ', m)
for n in mine:
    if n not in gen: print('NOT GENERATED (stale or wrong name)', n); bad += 1
print(f'{len(gen)} statements: {proved} proved ({extra} with listed extra hypotheses), '
      f'{missing} missing, {bad} differing/stale')
sys.exit(1 if bad else 0)
