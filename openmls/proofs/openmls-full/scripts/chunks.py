"""Split aeneas Lean output files into top-level declaration chunks.

`impl_def NAME ... := {` is how aeneas emits some trait impls (a macro of the
Aeneas library that unfolds the `trait_default` fields): treated like `def`."""
import re
KW = r'(?:noncomputable\s+)?(?:axiom|def|impl_def|structure|inductive|class|instance|opaque|theorem|abbrev)'
DEP = r'\b(?:core|alloc|std|tls_codec|openmls_traits|rayon|log|serde_core|either|zeroize)\.[A-Za-z0-9_.]*[A-Za-z0-9_]'

def chunks(path):
    lines = open(path).read().split('\n')
    # body starts after `namespace openmls`
    ns = [k for k, l in enumerate(lines) if l.startswith('namespace openmls')]
    i = ns[0] + 1 if ns else next(k for k, l in enumerate(lines) if l.startswith('/--'))
    out, cur, depth = [], [], 0
    for l in lines[i:]:
        if l.startswith('end openmls'):
            break
        starts = (l.startswith('/--') or l.startswith('mutual')) and depth == 0
        if starts and cur:
            out.append(cur); cur = []
        if l.startswith('mutual'): depth = 1
        if l == 'end' and depth: depth = 0
        cur.append(l)
    if cur: out.append(cur)
    res = []
    for c in out:
        text = '\n'.join(c)
        m = re.search(r'^(?:@\[[^\]]*\]\s*)*' + KW + r'\s+([^\s({:]+)', text, re.M | re.S)
        names = re.findall(r'^\s*(?:@\[[^\]]*\]\s*)*' + KW + r'\s+([^\s({:]+)', text, re.M)
        res.append((names, text))
    return res

def dep_ids(text):
    return set(re.findall(DEP, text))
