# openmls-full scripts

Helpers for the Lean project in `../lean/` (the hax output directory,
git-ignored). They can be run from anywhere; the Python scripts need python3
only.

## After every extraction

- `setup.sh`: turns `../lean/` into the Lean project (idempotent). It installs
  `../lakefile.toml`, links `../Assumptions`, `../Verification` and `../Harness`
  into it, runs the two post-processing scripts below on `Funs.lean`,
  regenerates `../Assumptions/FunsExternal.lean`, and prepares `lake
  comparator`: it installs `../comparator.json` and adds the import of
  `Assumptions/TrustBase.lean` to the challenge,
  `Extraction/ProofObligations.lean` (`../README.md`, "Verification").
- `fix_size_of.py`: replaces `core.mem.size_of <primitive type>` in the
  extracted code by its value (64-bit target). `size_of` is an opaque
  constant in the core models (types are erased at runtime, so it has no
  executable model); the extracted tls_codec derives call it on primitive
  types only.
- `fix_format.py`: the core models give `format!` no text (`fmt::Arguments`
  is `Unit`), which is harmless except in `Secret::kdf_expand_label`, the one
  place where the formatted string is used (`"MLS 1.0 " + label`): its
  `format!` block is replaced by `fmt_mls_label`
  (`../Assumptions/DepsModels.lean`).
- `gen_funs_external.py`: writes `../Assumptions/FunsExternal.lean` (the
  openmls functions without a body) from the template aeneas writes,
  `lean/OpenmlsFull/Extraction/FunsExternal_Template.lean`. It fixes the
  signatures of the `Debug` / `Display` `fmt` stubs (aeneas adds a backward
  function of the `&mut Formatter` argument, which the core models do not
  have) and turns the axioms into `opaque` stubs (`opaque_axioms.py`).
- `opaque_axioms.py`: a generated function `axiom` makes every caller
  noncomputable, even through dead code (`log::trace!`, a `Debug` impl on an
  error path), so the test-vector harness could not run it. An `opaque`
  constant is logically the same but compiles; its runtime value prints the
  name of the stub on stderr and fails.
- `patch-deps.sh`: applies `../dep-patches/` to the TlsCodec and TraitsCodec
  packages fetched by lake (see `../README.md`). Rerun when lake re-fetches
  them.
- `coverage.py [<lean dir>] [--markdown]`: per-module table of the openmls
  functions extracted with and without a body (`../README.md`, "Coverage").

## When the set of extracted items changes

The generated assumption files declare what the extracted code refers to
but no library defines. They are committed, so a build needs no extra step;
regenerate them when a re-extraction (after an upstream change or a tool
upgrade) refers to new dependency items (the build then fails with unknown
identifiers) or to new dependency traits.

- `regen_deps.sh <noccm Extraction dir>`: regenerates `../Assumptions/Deps.lean`,
  the dependency items (openmls_traits, log, std, ...) that neither the hax
  core models, the aeneas library, TlsCodec, TraitsCodec nor the hand-written
  models define, as axioms / opaque stubs. It needs a second aeneas run on
  the same LLBC without `-core-models-lib` (about 35 minutes), which gives
  the Lean declarations of the dependency items:

      aeneas -backend lean -split-files lean/llbc/openmls.llbc \
        -dest <dir> -subdir OpenmlsFull/Extraction

  and the libraries built in `lean/`
  (`lake build OpenmlsFull.Assumptions.MissingStdModels`). It runs, in
  sequence, `check_missing.py` (the dependency ids the Lean environment does
  not define), `extids.py` (the dependency ids the extraction uses) and
  `gen_deps.py` (the declarations, with `deps_header.lean` and
  `deps_prologue.lean`; `chunks.py` splits aeneas output into declarations).
  Names defined in `../Assumptions/DepsModels.lean` are skipped.
- `gen_external_names.py <lean dir> <out json>`: regenerates
  `../external-names.json`, the aeneas `-external-names` file (see
  `hax.toml`). It lists, for each dependency trait that openmls implements,
  the fields of its Lean structure (parent clauses by position, methods by
  name), so that aeneas emits exactly these fields in the impls
  (`-filter-trait-methods` drops the others, e.g. `Error::source`). Traits
  whose Lean structure has no fields (serde: empty structures in
  `Deps.lean`) get a row without items. It needs an extraction to read the
  impls from and `OpenmlsFull.Assumptions.Deps` built:

      scripts/gen_external_names.py lean external-names.json

## Proof tooling

These scripts check the proofs of `../Verification/` (`../Verification/README.md`)
against the generated statements and the trust base
(`../Assumptions/TrustBase.lean`). They need an extraction set up by `setup.sh`.

The panic-freedom scripts start from `PublicGroup::validate_commit` (`--root a,b`
to change it) and collect the declarations it reaches: `callgraph/parse.py`
splits `Funs.lean` and the `../Assumptions/` files into declarations,
`callgraph/reach.py` computes the transitive closure of the referenced constants
(an instance pulls in all its methods; `log`, `fmt`, Debug / Display / serde /
Error / Hash impls are cut).

- `check_statements.py` (run from `..`): every `<fn>.spec.proof` theorem of
  `lean/OpenmlsFull/Extraction/ProofObligations.lean` (the obligations aeneas
  generates from the hax contracts) is proved in `../Verification/*.lean` with
  exactly the generated statement, up to whitespace.
- `gen_pf_statements.py`: writes `lean/OpenmlsFull/Extraction/PanicFreedom.lean`
  (generated, never edited by hand): for every reachable `def` of `Funs.lean`
  returning `RustM _`, callees first, `theorem <f>.pf (binders) :
  ⦃ ⌜ True ⌝ ⦄ f args ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by sorry`, with the binders of the
  def. Rerun after every extraction; `lake build OpenmlsFull.Extraction.PanicFreedom`
  builds it (with `sorry` warnings).
- `check_pf_statements.py`: every `theorem <f>.pf` of `../Verification/**`
  has the generated statement (up to whitespace). Prints the proved / missing /
  differing counts; exit code 1 on a differing proof or one without a generated
  statement (missing proofs are not an error). A proof may add hypotheses only if
  `pf_hypotheses.txt` lists them (`<f> :: <binders>`, inserted after the
  generated binders); each is a trust-base item, a tree or codec invariant
  defined in `../Verification/PanicFreedom/`, or a local precondition justified
  on its line.
- `gen_trivial_specs.py`: writes `../Verification/Gen/Trivial.lean` (generated,
  committed): a `@[spec]` lemma `<f>.pf_trivial` for every reachable `def` whose
  body is a single `ok e` (postcondition `r = e`) and for the scalar constants
  (`r.val = N`, with `N` computed by the script and checked by Lean). Functions
  whose lemma does not build go to `trivial_skip.txt`.
- `axiom_gate.py`: `#print axioms` of the theorems listed in `axiom_targets.txt`;
  fails on any axiom that is neither in `axiom_allowlist.txt` (Lean's three, the
  trust-base axioms, the TlsCodec platform axioms) nor an opaque type of
  `../Assumptions/`. `--runner` replaces the command that runs Lean in `lean/`
  (default `lake env lean`).
