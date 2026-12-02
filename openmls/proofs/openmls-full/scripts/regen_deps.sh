#!/bin/sh
# Regenerate Assumptions/Deps.lean (see README.md in this directory).
# Usage: scripts/regen_deps.sh <noccm extraction dir>
#   <noccm extraction dir>: the OpenmlsFull/Extraction directory of an aeneas
#   run on lean/llbc/openmls.llbc WITHOUT `-core-models-lib`.
# Prerequisite: setup.sh was run and `lake build OpenmlsFull.Assumptions.MissingStdModels`
# succeeded in lean/ (the checks need the imported libraries built).
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
lean=$root/lean
tmp=$lean/regen-deps   # scratch, inside the git-ignored lean/
mkdir -p "$tmp"

noccm=${1:-}
if [ -z "$noccm" ]; then
  cat >&2 <<MSG
Usage: $0 <noccm Extraction dir>
Produce it (about 35 minutes) with
  aeneas -backend lean -split-files $lean/llbc/openmls.llbc \\
    -dest <dir> -subdir OpenmlsFull/Extraction
and pass <dir>/OpenmlsFull/Extraction.
MSG
  exit 1
fi

python3 "$here/check_missing.py" "$lean" "$noccm" "$tmp/missing.txt"
python3 "$here/extids.py" "$lean/OpenmlsFull/Extraction" > "$tmp/ext-ids.txt"
python3 "$here/gen_deps.py" "$noccm" "$tmp/ext-ids.txt" "$tmp/missing.txt" \
  "$root/Assumptions/Deps.lean" "$lean"
[ -f "$root/Assumptions/Deps.lean.unresolved" ] &&
  mv "$root/Assumptions/Deps.lean.unresolved" "$tmp/unresolved.txt" &&
  echo "unresolved dependency items: $tmp/unresolved.txt"
echo "Deps.lean regenerated; rebuild with 'lake build' in $lean"
