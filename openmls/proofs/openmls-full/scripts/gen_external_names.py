"""Generate the aeneas `-external-names` file describing the trait structures
that the openmls-full extraction implements.

Usage: gen_external_names.py <lean dir> <out json>

With `-filter-trait-methods` aeneas drops the methods of a trait impl that
the external description of the trait (a `trait_decls` row of the
`-external-names` file, with its `trait_items`) does not list. The Lean
structures of the CoreModels / TlsCodec / TraitsCodec traits have only some of
the Rust fields (e.g. `core.error.Error` has no `source`), so the file lists
exactly the fields of each Lean structure; traits without Lean structure fields
(serde, rayon: empty structures of `Deps.lean`) get a row without items, so
all their impl methods are dropped.

Steps:
 1. the traits implemented in `<lean dir>/OpenmlsFull/Extraction/{Funs,
    FunsExternal_Template}.lean` (doc comments `Trait implementation:
    [... {impl <TraitPath><generics> for ...}]`) other than `openmls::` ones;
 2. their Lean structure, resolved like in check_missing.py (as written, or
    under `CoreModels` / `Aeneas` / `Hax` / `Aeneas.Std`, or `openmls`, the
    namespace of `Deps.lean`), and its fields, read by one `lake env lean`
    run (needs the libraries and `OpenmlsFull.Assumptions.Deps` built);
 3. the rows. A field whose type is an application of a structure is a
    `parent_clause` (matched by position); a function (or `RustM`) field is a
    `method` (matched by Rust name = Lean field name); `has_default` says
    whether `<Struct>.<field>.default` exists. No `type` rows: associated
    types are structure parameters (`Self_Item`) whose names aeneas computes,
    as in its own builtin trait declarations.

The Lean field list is also written to `<lean dir>/external-names.fields.txt` (for review).
"""
import json, os, re, subprocess, sys

lean_dir, out = sys.argv[1:3]
ext = os.path.join(lean_dir, 'OpenmlsFull', 'Extraction')

IMPORTS = [
    'Aeneas', 'CoreModels', 'Hax',
    'TlsCodec.Extraction',
    'TlsCodec.Assumptions.MissingCoreModels',
    'TlsCodec.Assumptions.MissingThirdPartyModels',
    'TraitsCodec.Extraction',
    'OpenmlsFull.Assumptions.MissingStdModels',
    'OpenmlsFull.Assumptions.Deps',
]

# 1. implemented traits
traits = set()
impl_parents = {}   # trait -> parent clause field names of one impl, in Rust order
for f in ['Funs.lean', 'FunsExternal_Template.lean']:
    p = os.path.join(ext, f)
    if not os.path.exists(p):
        continue
    text = open(p).read()
    for chunk in re.split(r'(?m)^(?=/-- )', text):
        m = re.match(r'/-- Trait implementation: \[(.*)', chunk)
        im = m and re.search(r'\{impl ([\w:]+)', m.group(1))
        if not im or im.group(1).startswith('openmls::'):
            continue
        traits.add(im.group(1))
        k = chunk.find(':= {')
        if k >= 0 and im.group(1) not in impl_parents:
            # the leading `xxxInst :=` fields of the body, printed in the order
            # of the parent clauses of the Rust trait
            names = []
            for fm in re.finditer(r'^  (\w+) :=', chunk[k:], re.M):
                if not fm.group(1).endswith('Inst'):
                    break
                names.append(fm.group(1))
            impl_parents[im.group(1)] = names
traits = sorted(traits)

# 2. Lean structures and fields
check = os.path.join(lean_dir, 'GenExternalNames.lean')
with open(check, 'w') as fh:
    fh.write(''.join(f'import {m}\n' for m in IMPORTS))
    fh.write('open Lean Meta\n#eval show MetaM Unit from do\n  let env ← getEnv\n')
    fh.write('''  let instHead : Expr → Option Name := fun t =>
    match t.getAppFn with
    | .const c _ => if isStructure env c && !(`Aeneas.Std).isPrefixOf c then some c else none
    | _ => none
''')
    fh.write('  let traits : List String := [\n')
    fh.write(',\n'.join('    "%s"' % t.replace('::', '.') for t in traits))
    fh.write(''']
  for i in traits do
    let n := i.toName
    let cands := [n, (`CoreModels).append n, (`Aeneas).append n, (`Hax).append n,
                  (`Aeneas.Std).append n, (`openmls).append n]
    match cands.find? env.contains with
    | none => IO.println s!"TRAIT\\t{i}\\tNONE"
    | some r =>
      if !(isStructure env r) then IO.println s!"TRAIT\\t{i}\\tAXIOM\\t{r}"
      else
        IO.println s!"TRAIT\\t{i}\\tSTRUCT\\t{r}"
        let np := match env.find? r with
          | some (.inductInfo v) => v.numParams
          | _ => 0
        for f in getStructureFields env r do
          let some pi := getProjFnForField? env r f | continue
          let some ci := env.find? pi | continue
          let (cls, ty) ← forallBoundedTelescope ci.type (some (np + 1)) fun _ body => do
            let cls :=
              if body.isForall then "method"
              else match body.getAppFn with
                | .const c _ =>
                  if isStructure env c then "parent:" ++ c.toString
                  else if c == `Aeneas.Std.RustM || c == `RustM then "method"
                  else "const"
                | .sort _ => "type"
                | _ => "const"
            return (cls, toString (← ppExpr body))
          let d := env.contains (r ++ f ++ `default)
          IO.println s!"FIELD\\t{i}\\t{f}\\t{cls}\\t{d}\\t{ty.replace "\\n" " "}"
          if d then
            -- the trait structures (and the type binders) taken by the field
            -- (the Rust method clauses) and by `<Struct>.<field>.default`
            let some dci := env.find? (r ++ f ++ `default) | continue
            let scan (e : Expr) : MetaM (Nat × List String) :=
              forallTelescope e fun xs _ => do
                let mut nt := 0
                let mut hs : List String := []
                for x in xs do
                  let t ← inferType x
                  if t.isSort then nt := nt + 1
                  else match instHead t with
                    | some c => hs := hs ++ [c.toString]
                    | none => pure ()
                return (nt, hs)
            let (dnt, dhs) ← scan dci.type
            let (fnt, fhs) ← forallBoundedTelescope ci.type (some (np + 1)) fun _ body => scan body
            IO.println s!"DEFAULT\\t{i}\\t{f}\\t{dnt}\\t{",".intercalate dhs}\\t{fnt}\\t{",".intercalate fhs}\\t{np}"
''')
res = subprocess.run(['lake', 'env', 'lean', check], cwd=lean_dir, capture_output=True, text=True)
if res.returncode != 0:
    sys.exit(res.stdout + res.stderr)

info = {t.replace('::', '.'): {'kind': None, 'fields': [], 'defaults': {}} for t in traits}
for l in res.stdout.split('\n'):
    p = l.split('\t')
    if p[0] == 'TRAIT':
        info[p[1]]['kind'] = p[2]
        info[p[1]]['lean'] = p[3] if len(p) > 3 else None
    elif p[0] == 'DEFAULT':
        # field, #type binders / trait-structure binders of `.default`, then of the field
        info[p[1]]['defaults'][p[2]] = (int(p[3]), [x for x in p[4].split(',') if x],
                                        int(p[5]), [x for x in p[6].split(',') if x], int(p[7]))
    elif p[0] == 'FIELD':
        info[p[1]]['fields'].append((p[2], p[3].split(':')[0], p[4] == 'true', p[5], p[3].partition(':')[2]))

# 3. rows
def norm_head(h):
    h = re.sub(r'^(CoreModels|Aeneas\.Std|Aeneas|Hax|openmls)\.', '', h)
    h = re.sub(r'^core\.', '', h)
    return h.replace('.', '').lower()

def order_parents(rust, lean_parents, report):
    """Names of the Lean parent clause fields, in the order of the parent
    clauses of the Rust trait: aeneas matches them by position, and the Lean
    structure may order them differently (CoreModels `Error`: Display, Debug;
    Rust: Debug, Display). The Rust order is that of the leading `xxxInst`
    fields of an impl in Funs.lean, matched to the Lean fields by the trait
    they hold (`fmtDebugInst` ~ `core.fmt.Debug`)."""
    if len(lean_parents) < 2:
        return [n for n, _ in lean_parents]
    impl = impl_parents.get(rust)
    if impl is None or len(impl) != len(lean_parents):
        report.append(f'{rust}: parent clause order not checked (impl fields {impl}); Lean order used')
        return [n for n, _ in lean_parents]
    left, res = list(lean_parents), []
    for key in impl:
        k = key[:-len('Inst')].lower()
        k = k[4:] if k.startswith('core') else k
        last = lambda c: c[1].rsplit('.', 1)[-1].lower()
        cands = [c for c in left if norm_head(c[1]) == k]
        if not cands:   # `serializeInst` ~ `tls_codec.Serialize`: longest last component
            m = [c for c in left if k.endswith(last(c))]
            top = max((len(last(c)) for c in m), default=0)
            cands = [c for c in m if len(last(c)) == top]
        if len(cands) != 1:
            report.append(f'{rust}: cannot match impl field {key}; Lean order used')
            return [n for n, _ in lean_parents]
        res.append(cands[0][0]); left.remove(cands[0])
    if res != [n for n, _ in lean_parents]:
        report.append(f'{rust}: parent clauses reordered to the Rust order: {res}')
    return res

def default_clauses(rust, d, name):
    """`keep_trait_clauses` of the function row for the default method `name`,
    or None (reported) if it cannot be computed. aeneas passes the clauses of
    the Rust default method, [`Self: Trait`] ++ the method's own clauses (those
    of the Lean field type), while the Lean `.default` only takes the ones it
    uses, in the same order: match them as a subsequence by trait structure."""
    dnt, dhs, fnt, fhs, np = d['defaults'][name]
    rust_clauses = [d['lean']] + fhs
    keep, j = [], 0
    for c in rust_clauses:
        if j < len(dhs) and dhs[j] == c:
            keep.append(True); j += 1
        else:
            keep.append(False)
    if j != len(dhs):
        report.append(f'{rust}::{name}: cannot match the instance arguments of .default {dhs} '
                      f'to the clauses {rust_clauses}; has_default kept')
        return None
    if dnt != np + fnt:
        report.append(f'{rust}::{name}: .default takes {dnt} type parameters, expected {np + fnt}: '
                      'keep_params may be needed')
    return keep

decls, items, funs, report = [], [], [], []
for rust in traits:
    lean = rust.replace('::', '.')
    d = info[lean]
    if d['kind'] == 'NONE':
        report.append(f'no Lean definition: {rust} (no row)')
        continue
    if d['kind'] == 'STRUCT' and d['fields'] and d['lean'].startswith('openmls.'):
        # generated by aeneas itself in `Deps.lean`: nothing to filter
        report.append(f'{rust}: structure of Deps.lean ({d["lean"]}): no row')
        continue
    decls.append({'rust_pattern': rust, 'extract_name': lean})
    if d['kind'] == 'AXIOM':
        report.append(f'axiom without structure: {rust} ({d["lean"]}): no items')
        continue
    parents = order_parents(rust, [(f[0], f[4]) for f in d['fields'] if f[1] == 'parent'], report)
    for pos, name in enumerate(parents):
        items.append({'trait': rust, 'kind': 'parent_clause', 'pos': pos, 'extract': name})
    for name, cls, has_default, _, _ in d['fields']:
        if cls == 'parent':
            continue
        if cls == 'method':
            keep = default_clauses(rust, d, name) if has_default and name in d['defaults'] else None
            if keep is not None:
                # `has_default` would make aeneas synthesize this row with
                # `keep_trait_clauses = None`: all the clauses, `Self: Trait` included
                funs.append({'rust_pattern': f'{rust}::{name}', 'extract_name': f'{lean}.{name}.default',
                             'keep_trait_clauses': keep, 'has_default': False})
                has_default = False
            items.append({'trait': rust, 'kind': 'method', 'rust': name, 'extract': name,
                          'has_default': has_default})
        else:  # const / type fields: not expected, listed for review
            items.append({'trait': rust, 'kind': cls, 'rust': name, 'extract': name})
            report.append(f'{rust}: field {name} classified as {cls}')
    if not d['fields']:
        report.append(f'empty structure: {rust} ({d["lean"]}): no items')

with open(out, 'w') as fh:
    json.dump({'functions': funs, 'trait_decls': decls, 'trait_items': items}, fh, indent=2)
    fh.write('\n')
with open(os.path.join(lean_dir, 'external-names.fields.txt'), 'w') as fh:
    for rust in traits:
        d = info[rust.replace('::', '.')]
        fh.write(f'{rust} -> {d.get("lean")} [{d["kind"]}]\n')
        for name, cls, hd, ty, _ in d['fields']:
            fh.write(f'    {name} : {cls}{" (default)" if hd else ""} := {ty}\n')
print(f'{len(decls)} trait_decls, {len(items)} trait_items, {len(funs)} functions')
for f in funs:
    print(f"  fun {f['rust_pattern']} -> {f['extract_name']} keep_trait_clauses={f['keep_trait_clauses']}")
for r in report:
    print('  ' + r)
