"""List the dependency ids that the Lean environment of the openmls-full
project does not define.

Usage: check_missing.py <lean dir> <noccm Extraction dir> <out missing.txt>

The ids checked are those referred to by the extraction (`extids.py`) and by
the dependency items of the noccm run (aeneas without `-core-models-lib`),
so that `gen_deps.py` can follow the dependencies of the items it selects.
An id counts as defined if it resolves as written or under `CoreModels`,
`Aeneas`, `Hax` (and `Aeneas.Std` for non-core ids), as in the generated
files (`open CoreModels Aeneas`). Needs the imported libraries built.
"""
import os, re, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
from chunks import chunks, dep_ids

lean_dir, noccm, out = sys.argv[1:4]

# Everything that Assumptions/TypesExternal.lean imports except the
# generated Deps (which is what this check is for).
IMPORTS = [
    'Aeneas', 'CoreModels', 'Hax',
    'TlsCodec.Extraction',
    'TlsCodec.Assumptions.MissingCoreModels',
    'TlsCodec.Assumptions.MissingThirdPartyModels',
    'TraitsCodec.Extraction',
    'OpenmlsFull.Assumptions.MissingStdModels',
]

ids = set(subprocess.run([sys.executable, os.path.join(here, 'extids.py'),
                          os.path.join(lean_dir, 'OpenmlsFull', 'Extraction')],
                         capture_output=True, text=True, check=True).stdout.split())
for f in ['TypesExternal_Template.lean', 'Types.lean', 'FunsExternal_Template.lean', 'Funs.lean']:
    for names, text in chunks(os.path.join(noccm, f)):
        if '[openmls::' in text.split('\n', 1)[0]:
            continue
        ids |= dep_ids(text)
        ids |= set(names)

check = os.path.join(lean_dir, 'CheckMissing.lean')
with open(check, 'w') as fh:
    fh.write(''.join(f'import {m}\n' for m in IMPORTS))
    fh.write('open Lean in\n#eval show CoreM Unit from do\n  let env ← getEnv\n')
    fh.write('  let ids : List String := [\n')
    fh.write(',\n'.join(f'    "{i}"' for i in sorted(ids)))
    fh.write(''']
  for i in ids do
    let n := i.toName
    let cands := [n, (`CoreModels).append n, (`Aeneas).append n, (`Hax).append n]
    let cands := if i.startsWith "core." || i.startsWith "alloc." then cands
      else cands ++ [(`Aeneas.Std).append n]
    if !(cands.any env.contains) then IO.println s!"MISSING {i}"
''')
res = subprocess.run(['lake', 'env', 'lean', check], cwd=lean_dir, capture_output=True, text=True)
missing = sorted(l[len('MISSING '):] for l in res.stdout.split('\n') if l.startswith('MISSING '))
if res.returncode != 0:
    sys.exit(res.stdout + res.stderr)
open(out, 'w').write('\n'.join(missing) + '\n')
print(f'{len(ids)} ids checked, {len(missing)} missing')
