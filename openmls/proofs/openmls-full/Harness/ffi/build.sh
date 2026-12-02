#!/bin/sh
# Builds lean/.lake/ffi/libopenmls_harness_ffi.so (Rust crate + C shim, shim .so over the Rust .so).
# Needs: rustup toolchain nightly-2026-09-17, lean on PATH (for lean/lean.h), cc.
set -e
here=$(cd -P "$(dirname "$0")" && pwd -P)
out=${1:-$here/../../lean/.lake/ffi}
mkdir -p "$out"
export RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-nightly-2026-09-17}
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$out/target}
cargo build --release --offline --manifest-path "$here/Cargo.toml"
leaninc=$(lean --print-prefix)/include
cc -shared -fPIC -O2 -I"$leaninc" "$here/shim.c" \
   -L"$CARGO_TARGET_DIR/release" -lopenmls_harness_rs \
   -Wl,-rpath,"$CARGO_TARGET_DIR/release" -o "$out/libopenmls_harness_ffi.so"
echo "built $out/libopenmls_harness_ffi.so"
