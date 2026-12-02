"""WORKAROUND (core models): `format!("MLS 1.0 {label}")` of `Secret::kdf_expand_label`.

Usage: fix_format.py <Funs.lean>...   (rewrites in place; idempotent)

`core.fmt.Arguments` is `Unit` in CoreModels and `alloc.fmt.format` returns the empty
string, so every `format!` yields "". `kdf_expand_label` (the only live use: the others
are on error paths and under `log`) would then derive with the label "", and every
secret of the key schedule would be wrong. The block that builds the label

    let a <- ...Argument.new_display ... label
    let a1 <- ...Arguments.new (...) (Array.make 1#usize [ a ])
    let s <- alloc.fmt.format a1

is replaced by `let s <- fmt_mls_label label` (`Assumptions/DepsModels.lean`:
"MLS 1.0 " ++ label). Proper fix: a text-carrying model of `fmt::Arguments` in the
core models.
"""
import re, sys

BLOCK = re.compile(
    r'(def ciphersuite\.secret\.Secret\.kdf_expand_label\b.*?:= do\n)'
    r'  let a ←\n    core\.fmt\.rt\.Argument\.new_display \(core\.Shared0T\.Insts\.CoreFmtDisplay\n'
    r'      core\.Str\.Insts\.CoreFmtDisplay\) label\n'
    r'  let a1 ←\n    core\.fmt\.Arguments\.new\n.*?\(Array\.make 1#usize \[ a \]\)\n'
    r'  let s ← alloc\.fmt\.format a1\n', re.S)

for f in sys.argv[1:]:
    s = open(f).read()
    s, n = BLOCK.subn(lambda m: m.group(1) + '  let s ← fmt_mls_label label\n', s, count=1)
    open(f, 'w').write(s)
    print(f'{f}: {n} kdf_expand_label format block replaced '
          f'({"already done" if n == 0 and "fmt_mls_label label" in s else "ok" if n else "NOT FOUND"})')
