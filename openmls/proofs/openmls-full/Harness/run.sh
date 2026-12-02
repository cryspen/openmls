#!/bin/sh
# Runs the test-vector harness with the FFI crypto provider loaded:
#   Harness/run.sh [test_vectors dir [vector,...]]   (see README.md)
# Builds lean/.lake/ffi/libopenmls_harness_ffi.so first if it is missing.
# Needs `lean`/`lake` on PATH. Set CRYPTO_TEST=1 to run CryptoTest.lean instead.
set -e
here=$(cd -P "$(dirname "$0")" && pwd -P)
lean_dir=$here/../lean
lib=$lean_dir/.lake/ffi/libopenmls_harness_ffi.so
[ -f "$lib" ] || "$here/ffi/build.sh"
cd "$lean_dir"
if [ -n "$CRYPTO_TEST" ]; then
  exec lake env lean --load-dynlib=.lake/ffi/libopenmls_harness_ffi.so --run Harness/CryptoTest.lean
fi
exec lake env lean --load-dynlib=.lake/ffi/libopenmls_harness_ffi.so --run Harness/Main.lean "$@"
