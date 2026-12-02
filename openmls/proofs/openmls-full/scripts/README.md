# openmls-full scripts

Helpers for the Lean project in `../lean/` (the hax output directory,
git-ignored). They can be run from anywhere; the Python scripts need python3
only.

## After every extraction

- `setup.sh`: turns `../lean/` into the Lean project (idempotent). It installs
  `../lakefile.toml`, links `../Assumptions` and `../Harness` into it, runs the
  two post-processing scripts below on `Funs.lean` and regenerates
  `../Assumptions/FunsExternal.lean`.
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
