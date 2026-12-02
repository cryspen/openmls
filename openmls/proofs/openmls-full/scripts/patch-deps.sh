#!/bin/sh
# Apply ../dep-patches/ to the TlsCodec and TraitsCodec Lean packages fetched
# by lake (lean/.lake/packages/). Idempotent: a patch already applied is
# skipped. Rerun after lake re-fetches a package. See ../README.md.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
pkgs=$root/lean/.lake/packages

apply() {  # apply <package> <patch>
  dir=$pkgs/$1 patch=$root/dep-patches/$2
  if [ ! -d "$dir" ]; then
    echo "error: $dir missing; run 'lake exe cache get' (or 'lake update') in lean/ first" >&2
    exit 1
  fi
  if git -C "$dir" apply --reverse --check "$patch" 2>/dev/null; then
    echo "$1: $2 already applied"
  else
    git -C "$dir" apply "$patch"
    echo "$1: $2 applied"
  fi
}

apply TlsCodec tls_codec-formats.patch
apply TlsCodec tls_codec-verification-fixes.patch
apply TraitsCodec traits-codec-size_of.patch
