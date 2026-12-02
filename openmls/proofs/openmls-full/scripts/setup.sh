#!/bin/sh
# Turn the hax output directory `lean/` into the Lean project of openmls-full.
# Run after every `cargo hax extract openmls-full` (idempotent, from anywhere).
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")          # openmls/proofs/openmls-full
lean=$root/lean

if [ ! -f "$lean/OpenmlsFull/Extraction/Funs.lean" ]; then
  echo "error: no extraction in $lean; run 'cargo hax extract openmls-full' first" >&2
  exit 1
fi

# The versioned lakefile replaces the one hax generates (which pins other
# revisions of the aeneas and hax Lean libraries and has no harness library).
cp "$root/lakefile.toml" "$lean/lakefile.toml"

# hax seeds `lean/OpenmlsFull/Assumptions/` with templates and
# `lean/OpenmlsFull/Verification/ProofObligations.lean`; the versioned files
# live in ../Assumptions and ../Verification. Same for the test-vector harness.
for d in Assumptions Verification; do
  link=$lean/OpenmlsFull/$d
  if [ -L "$link" ]; then rm "$link"; elif [ -d "$link" ]; then rm -r "$link"; fi
  ln -s ../../$d "$link"
done
ln -sfn ../Harness "$lean/Harness"

# Post-processing of the extracted code (see the scripts): `size_of` of
# primitive types by its value, and the one `format!` whose result matters.
python3 "$here/fix_size_of.py" "$lean/OpenmlsFull/Extraction/Funs.lean"
python3 "$here/fix_format.py" "$lean/OpenmlsFull/Extraction/Funs.lean"

# Assumptions/FunsExternal.lean (the openmls functions without a body) from
# the aeneas template of this extraction.
python3 "$here/gen_funs_external.py" "$lean" "$root/Assumptions/FunsExternal.lean"

# `lake comparator` (see README.md): the challenge is the generated
# Extraction/ProofObligations.lean (every obligation, proved by `sorry`) plus
# the axioms of the trust base, which must be declared, with the same
# statements, in the challenge's environment: import Assumptions/TrustBase.
po=$lean/OpenmlsFull/Extraction/ProofObligations.lean
if ! grep -q '^public import OpenmlsFull.Assumptions.TrustBase$' "$po"; then
  sed -i 's/^public import OpenmlsFull.Extraction.Specs$/&\npublic import OpenmlsFull.Assumptions.TrustBase/' "$po"
  grep -q '^public import OpenmlsFull.Assumptions.TrustBase$' "$po" || {
    echo "error: could not add the TrustBase import to $po" >&2; exit 1; }
fi
cp "$root/comparator.json" "$lean/comparator.json"

cat <<MSG
Lean project ready: $lean
Next steps:
  cd $lean
  lake exe cache get              # fetch the dependencies and the mathlib cache
  ../scripts/patch-deps.sh        # patch the TlsCodec / TraitsCodec packages
  lake build                      # the extracted code and the proofs
  lake build Harness              # the test-vector harness, then ../Harness/run.sh
  lake comparator                 # check the proofs (see scripts/README.md)
MSG
