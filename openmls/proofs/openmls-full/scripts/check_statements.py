"""Check that the handwritten proofs in ../Verification state exactly the
generated obligations (`<fn>.spec.proof` theorems of
lean/OpenmlsFull/Extraction/ProofObligations.lean), up to whitespace.

Usage: python3 scripts/check_statements.py   (from proofs/openmls-full)
Prints the missing / differing theorems; exit code 1 if any. Only function
contracts (`.spec.proof`) are checked, not the `<impl>.Lawful` obligations.
"""
import re,sys,glob
def stmts(text):
    out={}
    for m in re.finditer(r'(?ms)^theorem\s+([\w.]+\.spec\.proof)\b(.*?):=\s*by', text):
        out[m.group(1)]=' '.join(m.group(2).split())
    return out
gen=stmts(open('lean/OpenmlsFull/Extraction/ProofObligations.lean').read())
mine={}
for f in glob.glob('Verification/*.lean'):
    if f.endswith('ProofObligations.lean'): continue
    mine.update(stmts(open(f).read()))
bad=0
for n,s in gen.items():
    if n not in mine: print('MISSING',n); bad+=1
    elif mine[n]!=s: print('DIFFERS',n); bad+=1
print(f'{len(gen)} obligations, {len(gen)-bad} matching'); sys.exit(1 if bad else 0)
