"""Ids of dependency items referenced by the main extraction (usage: extids.py <Extraction dir>)."""
import os, re, sys
d = sys.argv[1]
pre = r'(?:core|alloc|std|openmls_traits|tls_codec|rayon|log|serde_core|zeroize|[a-z_0-9]+_[a-z_0-9]*)'
ids = set()
# FunsExternal_Template.lean: the signatures of the opaque functions, which
# Assumptions/FunsExternal.lean (generated from it) declares as axioms.
for f in ['Types.lean', 'Funs.lean', 'Specs.lean', 'ProofObligations.lean', 'FunsExternal_Template.lean']:
    if not os.path.exists(f'{d}/{f}'): continue
    for line in open(f'{d}/{f}', errors='replace'):
        if line.lstrip().startswith('--') or line.lstrip().startswith('/--'): continue
        for m in re.finditer(r'(?<![\w.])((?:core|alloc|std|openmls_traits|tls_codec|rayon|log|serde_core|zeroize)\.[A-Za-z0-9_\'.]*[A-Za-z0-9_\'])', line):
            ids.add(m.group(1))
print('\n'.join(sorted(ids)))
