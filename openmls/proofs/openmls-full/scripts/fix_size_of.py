"""WORKAROUND (aeneas): replace `core.mem.size_of <primitive>` by its value.

Usage: fix_size_of.py <Funs.lean>...   (rewrites in place; idempotent)

`core::mem::size_of::<T>()` is extracted as `core.mem.size_of T`, with
`core.mem.size_of (T : Type _) : RustM Std.Usize` an opaque constant of
TlsCodec's MissingCoreModels (specified by axioms `size_of_U8 = ok 1#usize`,
...). No executable model can exist (types are erased at runtime), so every
caller fails when run (test-vector harness). The tls_codec derives call it on
primitive types only; until aeneas evaluates `size_of` of primitive types at
extraction, this replaces the calls by their values (the values of the
`size_of_*` axioms; a 64-bit target for `usize`).
"""
import re, sys

SIZES = {'Std.U8': 1, 'Std.U16': 2, 'Std.U32': 4, 'Std.U64': 8, 'Std.U128': 16,
         'Std.I8': 1, 'Std.I16': 2, 'Std.I32': 4, 'Std.I64': 8, 'Std.I128': 16,
         'Std.Usize': 8, 'Std.Isize': 8, 'U24': 3, 'tls_codec.U24': 3}
CALL = re.compile(r'core\.mem\.size_of (' + '|'.join(re.escape(k) for k in SIZES) + r')(?![\w.])')

for f in sys.argv[1:]:
    s = open(f).read()
    s, n = CALL.subn(lambda m: f'(ok {SIZES[m.group(1)]}#usize : RustM Std.Usize)', s)
    open(f, 'w').write(s)
    left = len(re.findall(r'core\.mem\.size_of\b', s))
    print(f'{f}: {n} size_of calls replaced, {left} left')
