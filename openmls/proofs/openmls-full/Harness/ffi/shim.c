/* Lean <-> Rust glue for Harness/Crypto.lean (`Harness.Crypto.ffiCall`).
   The Lean interpreter ignores the `@[extern "ohf_call_lean"]` name and looks up
   `lp_<package>_<mangled>` / `..___boxed` (module of a Lake package: `lp_` prefix), so both are exported (boxed: owned args). */
#include <lean/lean.h>
#include <string.h>
extern unsigned char* ohf_call(const unsigned char*, size_t, size_t*);
extern void ohf_free(unsigned char*, size_t);

static lean_obj_res call(b_lean_obj_arg a) {
  size_t n; unsigned char* p = ohf_call(lean_sarray_cptr(a), lean_sarray_size(a), &n);
  lean_object* r = lean_alloc_sarray(1, n, n);
  memcpy(lean_sarray_cptr(r), p, n); ohf_free(p, n); return r;
}
LEAN_EXPORT lean_obj_res ohf_call_lean(b_lean_obj_arg a) { return call(a); }
#ifndef NATIVE
LEAN_EXPORT lean_obj_res lp_OpenmlsFull_Harness_Crypto_ffiCall(b_lean_obj_arg a) { return call(a); }
LEAN_EXPORT lean_obj_res lp_OpenmlsFull_Harness_Crypto_ffiCall___boxed(lean_obj_arg a) {
  lean_object* r = call(a); lean_dec(a); return r; }
#endif
