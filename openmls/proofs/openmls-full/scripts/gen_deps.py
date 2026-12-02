"""Generate OpenmlsFull/Deps.lean: the dependency items the openmls-full
extraction needs and that neither CoreModels nor Aeneas define.

Inputs: an aeneas run on the same LLBC without -core-models-lib (noccm), the
list of ids used by the main extraction (main-ids), and the ids missing from
the Lean environment (missing-all, computed by CheckExt.lean)."""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chunks import chunks, dep_ids, DEP
from opaque_axioms import to_opaque

noccm, main_ids, missing_all, out, lean_dir = sys.argv[1:6]
# lean_dir: the Lean project (its .lake/packages/hax/CoreModels is parsed for trait fields)
files = ['TypesExternal_Template.lean', 'Types.lean', 'FunsExternal_Template.lean', 'Funs.lean']
allc = []
for f in files:
    for names, text in chunks(noccm + '/' + f):
        first = text.split('\n', 1)[0]
        if '[openmls::' in first:      # local item: defined by the main extraction
            continue
        allc.append((f, names, text))
missing = set(l.strip() for l in open(missing_all) if l.strip())
# Items modelled by hand after Deps.lean (Assumptions/DepsModels.lean) count as
# defined.
_models = os.path.join(os.path.dirname(os.path.abspath(out)), 'DepsModels.lean')
if os.path.exists(_models):
    missing -= set(re.findall(r'^(?:def|opaque|axiom)\s+(\S+)', open(_models).read(), re.M))
need = set(l.strip() for l in open(main_ids) if l.strip()) & missing

# Mutually recursive dependency traits: aeneas emits them as separate
# structures that do not typecheck. They are only used in signatures of
# axioms (serde is opaque, rayon/dependency functions are axioms): make them
# empty structures (so that impls of them, written `{ }` by aeneas, elaborate;
# `external-names.json` lists them without items, which drops all impl methods).
RECURSIVE_TRAITS = re.compile(r'^(serde_core\.(de|ser)\.|rayon\.iter\.)')
def opaquify(names, text):
    m = re.search(r'^structure (\S+)((?:\s*\([^)]*\))*)\s*where', text, re.M | re.S)
    if not m or not RECURSIVE_TRAITS.match(m.group(1)):
        return text
    doc = text[:text.index('-/') + 2]
    params = ' '.join(m.group(2).split())
    return f'{doc}\nstructure {m.group(1)} {params} : Type'

byname = {}
for idx, (f, names, text) in enumerate(allc):
    for n in names:
        byname.setdefault(n, idx)
def defined(c):
    """A chunk none of whose declared names is missing from the Lean
    environment is already defined there (e.g. by TraitsCodec): re-declaring it
    in Deps.lean (namespace `openmls`) would create a clashing
    `openmls.<name>`."""
    return not any(n in missing for n in allc[c][1])

def resolve(i):
    """(chunk, prefix) providing id `i`; the chunk's declared names are renamed
    to `prefix.name` (prefix '' = unchanged). Candidates, longest prefix `p` of
    `i` first (`X.Insts.Y` / `X.Lawful` / `X.Blanket` / `X.field` ids without a
    chunk of their own fall back to the chunk of `X`):
      1. a chunk declaring `p`;
      2. a chunk declaring `p` without its first component `crate.`: the noccm
         run names an impl by its Self type only (`Tuple.Insts.Foo`,
         `P.Insts.Bar`, `U16.Insts.CoreCmpOrd.cmp`) where the main run (which
         knows the defining crate) says `log.Tuple.Insts.Foo`, `core.P...`.
    Chunks already defined in the environment are never selected: the id stays
    unresolved."""
    p = i
    while p:
        if p in byname:
            return None if defined(byname[p]) else (byname[p], '')
        q = p.split('.', 1)[1] if '.' in p else ''
        if q and q in byname and not defined(byname[q]):
            return byname[q], p[:len(p) - len(q) - 1]
        if '.' not in p:
            return None
        p = p.rsplit('.', 1)[0]
    return None

def rename(names, prefix, text):
    """Prefix `names` (the declared names of the chunk, and the other noccm
    items it refers to, which share its crate; what extends them, e.g. the
    `.call_mut` field axioms, is covered) with `prefix.` in the chunk text."""
    refs = {t for t in re.findall(r'[\w.]+', text) if t in byname and t in missing and not re.match(DEP, t)}
    for n in sorted(set(names) | refs, key=len, reverse=True):
        text = re.sub(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', prefix + '.' + n, text)
    return text

# Trait impls whose body refers to Aeneas builtins that the core models do not
# have, or that implement an opaque trait: axioms with the same type.
AXIOM_IMPLS = {
    'alloc.alloc.Global.Insts.CoreAllocAllocatorClone',
    'core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter',
    'alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT',
}
def axiomatize(names, text):
    m = re.search(r'^(?:@\[[^\]]*(?:\[[^\]]*\][^\]]*)*\]\s*)?(?:impl_def|def)\s+(\S+)(.*?):=\s*\{', text, re.M | re.S)
    if not m:
        return text
    sig = m.group(2)
    tm = re.search(r':\s*(\S+)', sig[sig.rfind(')') + 1:] if ')' in sig else sig)
    trait = None
    head = sig.split(':')
    if not (m.group(1) in AXIOM_IMPLS or re.search(r':\s*\n?\s*(serde_core\.(de|ser)\.|rayon\.iter\.)', sig)):
        return text
    doc = text[:text.index('-/') + 2]
    return f'{doc}\naxiom {m.group(1)}{sig.rstrip()}'

# Fields of the CoreModels traits. CoreModels models only part of each std
# trait (e.g. `Iterator` has just `next`): an impl of such a trait emitted by
# aeneas without core models lists more fields, which are dropped here.
def coremodels_fields(lean_dir):
    """{full trait name: [field names]} parsed from the `structure` declarations
    of the CoreModels sources (namespace `CoreModels.core` / `CoreModels.alloc`)."""
    res = {}
    base = os.path.join(lean_dir, '.lake', 'packages', 'hax', 'CoreModels')
    for sub in ['Core', 'Alloc']:
        for f in ['Types.lean']:
            path = os.path.join(base, sub, f)
            if not os.path.exists(path):
                continue
            ns = ''
            cur = None
            for l in open(path).read().split('\n'):
                m = re.match(r'namespace CoreModels\.(\w+)\s*$', l)
                if m: ns = m.group(1) + '.'
                m = re.match(r'structure (\S+)', l)
                if m:
                    cur = res.setdefault(ns + m.group(1), [])
                    continue
                if cur is not None:
                    m = re.match(r"  ([A-Za-z_«][\w'»]*) :", l)
                    if m and not l.startswith('   '):
                        cur.append(m.group(1))
                    elif l and not l.startswith(' ') and not l.startswith('where'):
                        cur = None
    return res
CM_FIELDS = coremodels_fields(lean_dir)

# Same for the trait structures generated into Deps.lean itself (e.g.
# `core.iter.traits.collect.Extend` of deps_prologue.lean, with only its
# required methods): impls
# emitted without core models may list provided methods the structure lacks.
_prologue = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'deps_prologue.lean')).read()
for _text in [t for _, _, t in allc] + [_prologue]:
    for _m in re.finditer(r'^structure (\S+)[^\n]*(?:\n(?!\S).*)*', _text, re.M):
        if _m.group(1) in CM_FIELDS:
            continue
        CM_FIELDS[_m.group(1)] = re.findall(r"^  ([A-Za-z_«][\w'»]*) :", _m.group(0), re.M)

def split_impl(text):
    """(prefix up to and including `:= {`, trait name, fields, suffix) of a
    `def`/`impl_def NAME binders : Trait args := { fields }` chunk, or None."""
    m = re.search(r'^(?:@\[[^\]]*(?:\[[^\]]*\][^\]]*)*\]\s*)?(?:impl_def|def)\s', text, re.M)
    k = text.find(':= {', m.end()) if m else -1
    if k < 0 or not text.rstrip().endswith('}'):
        return None
    # the result type starts at the first `:` outside brackets
    depth, j = 0, m.end()
    while j < k:
        c = text[j]
        if c in '({[': depth += 1
        elif c in ')}]': depth -= 1
        elif c == ':' and depth == 0: break
        j += 1
    tm = re.match(r'\s*(\S+)', text[j + 1:k])
    if j >= k or not tm:
        return None
    body = text[k + 4:text.rstrip().rfind('}')]
    fields = []  # [(name, text)]
    for l in body.split('\n'):
        fm = re.match(r"  ([A-Za-z_«][\w'»]*)\s*:=", l)
        if fm or not fields:
            fields.append([fm.group(1) if fm else None, l])
        else:
            fields[-1][1] += '\n' + l
    fields = [f for f in fields if f[1].strip()]
    return text[:k + 4], tm.group(1), fields

def filter_impl(text):
    """Impls of a CoreModels trait: keep only the fields of the CoreModels
    structure (matching field names up to the case of the first letter, e.g.
    `partialEqInst` / `PartialEqInst`) and use `.default` for the provided
    methods (CoreModels names them `.default`, aeneas `.trait_default`)."""
    sp = split_impl(text)
    if not sp or sp[1] not in CM_FIELDS:
        return text
    pre, trait, fields = sp
    norm = lambda f: f.strip('«»')[:1].lower() + f.strip('«»')[1:]
    allowed = {norm(f): f for f in CM_FIELDS[trait]}
    out = []
    for name, ftext in fields:
        if name is None: continue
        real = allowed.get(norm(name))
        if real is None: continue
        out.append(ftext.replace('  ' + name + ' :=', '  ' + real + ' :=', 1).replace('.trait_default', '.default'))
    return pre + '\n' + '\n'.join(o.rstrip() for o in out) + '\n}'

# `X.default` axioms (provided trait methods that are opaque): `impl_def` cannot
# unfold them, so an impl field `f := X.default Impl ...` that passes the impl
# itself is replaced by a dedicated axiom `Impl.f`.
DEFAULT_AXIOMS = {}
for _f, _names, _text in allc:
    for _n in _names:
        if '@[trait_default' in _text and re.search(r'^axiom ' + re.escape(_n) + r'\b', _text, re.M):
            DEFAULT_AXIOMS[_n] = _text

def groups(s):
    """Top-level pieces of `s`: bracketed groups and words (whitespace-normalized)."""
    res, depth, cur = [], 0, ''
    for c in ' '.join(s.split()) + ' ':
        if c in '({[': depth += 1
        elif c in ')}]': depth -= 1
        if c == ' ' and depth == 0:
            if cur: res.append(cur)
            cur = ''
        else:
            cur += c
    return res

def split_colon(s):
    """(binders, type) of `binders : type` at the first top-level `:`."""
    depth = 0
    for j, c in enumerate(s):
        if c in '({[': depth += 1
        elif c in ')}]': depth -= 1
        elif c == ':' and depth == 0 and s[j + 1:j + 2] != '=':
            return s[:j], s[j + 1:]
    return s, ''

def axiomatize_defaults(text):
    """Emit `axiom Impl.field` (the signature of `X.default` without the
    self-instance argument, instantiated for the impl) before an impl chunk
    whose field applies an `X.default` axiom to the impl itself, and use it."""
    sp = split_impl(text)
    m = re.search(r'^(?:@\[[^\]]*(?:\[[^\]]*\][^\]]*)*\]\s*)?(?:impl_def|def)\s+(\S+)(.*)$', sp[0], re.M | re.S) if sp else None
    if not m:
        return text
    impl = m.group(1)
    ibinders, ityp = split_colon(m.group(2).rsplit(':=', 1)[0])
    ibinders = groups(ibinders)
    targs = groups(ityp)[1:]
    axioms, out = [], []
    for name, ftext in sp[2]:
        out.append(ftext)
        am = re.search(r'(?<![\w.])([\w.]+\.default)\s+(?:' + re.escape(impl) + r'(?![\w.])|\(' + re.escape(impl) + r'(?![\w.])[^()]*\))', ftext)
        if not name or not am or am.group(1) not in DEFAULT_AXIOMS:
            continue
        asig = re.search(r'^axiom\s+\S+(.*)', DEFAULT_AXIOMS[am.group(1)], re.M | re.S).group(1)
        abinders, atyp = split_colon(asig)
        abinders = groups(abinders)
        selfi = next((b for b in abinders if b[0] == '('), None)   # self-instance: first explicit binder
        if not selfi:
            continue
        # instantiate the trait parameters (`Self`, `Clause0_...`) by the impl's trait arguments
        sub = dict(zip(groups(split_colon(selfi[1:-1])[1])[1:], targs))
        atyp = re.sub(r'(?<![\w.])(\w+)(?![\w.])', lambda x: sub.get(x.group(1), x.group(1)), ' '.join(atyp.split()))
        fb = re.match(r'\s*' + re.escape(name) + r'\s*:=\s*fun\s(.*?)=>', ftext, re.S)
        fbinders = groups(fb.group(1)) if fb else []
        ax = f'{impl}.{name}'
        axioms.append(f'/-- `{am.group(1)}` is an axiom, which `impl_def` cannot unfold; use a dedicated axiom\n    instead. -/\naxiom {ax}\n  ' + ' '.join(ibinders + fbinders) + f' :\n  {atyp.strip()}')
        args = ' '.join(re.match(r'[({]\s*([^:]*?)\s*:', b).group(1) for b in ibinders if b[0] == '(')
        out[-1] = ftext[:am.start()] + ax + (' ' + args if args else '') + ftext[am.end():]
    if not axioms:
        return text
    body = '\n'.join(out)
    return '\n\n'.join(axioms) + '\n\n' + sp[0] + '\n' + body.rstrip() + '\n' + text[text.rstrip().rfind('}'):]

def fix(text):
    # CoreModels field names of the iterator traits.
    text = text.replace('  iteratorInst :=', '  iteratorIteratorInst :=')
    # Rust's `core::cmp::Ordering` is `core.cmp.Ordering` in CoreModels, the
    # noccm run uses the Aeneas builtin `Ordering` (not in strings / qualified names).
    text = re.sub(r'(?<![\w.:«])Ordering\b', 'core.cmp.Ordering', text)
    return text

def drop_allocator(names, text):
    """The noccm run keeps the allocator parameter of `Vec` / `Box` functions as
    an explicit `(A : Type _)` binder (and passes it in the impls), whereas
    CoreModels' `Vec T` has none and the main extraction does not pass it."""
    if not re.match(r'(alloc\.)?(vec\.Vec|boxed\.|\w+\.Insts\.\w*Vec\b)', names[0]) or '(A : Type _)' not in text:
        return text
    text = re.sub(r'\s*\(A : Type _\)', '', text, count=1)
    return re.sub(r'((?:alloc\.)?[\w.]+\.Insts\.[\w.]+|alloc\.vec\.[\w.]+)\s+A\b', r'\1', text)

def fix_closure_self(name, text):
    """noccm prints the Self type of the `call_once` / `call_mut` axioms of
    closure-like impls (`P.Insts.CoreOpsFunctionFnOnceTupleTU`) without
    parentheses: `T → RustM U → T → RustM U`, for Self = `T → RustM U`. Take
    Self from the impl (`core.ops.function.FnOnce (T → RustM U) T U`) and
    parenthesize it in the axiom."""
    m = re.match(r'(P\.Insts\.\w+)\.(?:call_once|call_mut)$', name)
    if not m or m.group(1) not in byname:
        return text
    impl = ' '.join(allc[byname[m.group(1)]][2].split())
    sm = re.search(r'core\.ops\.function\.Fn(?:Once|Mut) \(([^()]*(?:\([^()]*\)[^()]*)*)\)', impl)
    if not sm or '→' not in sm.group(1):
        return text
    pat = r'(\n\s+)' + r'\s+'.join(re.escape(w) for w in sm.group(1).split()) + r'(\s+→)'
    return re.sub(pat, lambda x: x.group(1) + '(' + sm.group(1) + ')' + x.group(2), text, count=1)

def transform(key):
    i, prefix = key
    text = fix(axiomatize_defaults(filter_impl(axiomatize(allc[i][1], opaquify(allc[i][1], allc[i][2])))))
    for n in allc[i][1]: text = fix_closure_self(n, text)
    text = drop_allocator(allc[i][1], text)
    return rename(allc[i][1], prefix, text) if prefix else text

sel, unresolved, queue = set(), set(), list(need)
while queue:
    i = queue.pop()
    c = resolve(i)
    if c is None:
        unresolved.add(i); continue
    if c in sel:
        continue
    sel.add(c)
    text = transform(c)  # dependencies of the final text (dropped fields do not count)
    for d in dep_ids(text):
        # `d` may be a renamed id (`core.P.Insts.X`, noccm: `P.Insts.X`)
        if d in missing or d.split('.', 1)[-1] in missing:
            queue.append(d)

def lawful(text):
    """Empty `X.Lawful` Prop structures for the trait structures `X` of `text`
    that the main extraction refers to as `X.Lawful` (its Specs.lean) and that
    nobody defines (`need` only has ids missing from the environment): the
    dependency traits have no hax contracts. Parameters: those of the trait,
    then the instance."""
    res = []
    # `where` (trait with fields) or `: Type` (the empty serde / rayon traits)
    for m in re.finditer(r'^structure (\S+)((?:\s*\([^)]*\))*)\s*(?:where|: Type$)', text, re.M):
        name = m.group(1)
        if name + '.Lawful' not in need:
            continue
        params = ' '.join(m.group(2).split())
        args = ' '.join(x for b in groups(params) for x in split_colon(b[1:-1])[0].split())
        res.append(f'/-- Empty: the dependency trait `{name}` has no hax contracts. -/\n'
                   f'structure {name}.Lawful {params}\n  (Inst : {name} {args}) : Prop where')
    return res

body = []
for k in sorted(sel):
    t = transform(k).rstrip()
    body.append('\n\n'.join([t] + lawful(t)))
here = os.path.dirname(os.path.abspath(__file__))
hdr = open(os.path.join(here, 'deps_header.lean')).read() + open(os.path.join(here, 'deps_prologue.lean')).read()
# Function axioms as `opaque` (compilable: see opaque_axioms.py).
text, _ = to_opaque('\n\n'.join(body))
open(out, 'w').write(hdr + text + '\n\nend openmls\nend\n')
open(out + '.unresolved', 'w').write('\n'.join(sorted(unresolved)) + '\n')
print('selected', len(sel), 'unresolved', len(unresolved))
