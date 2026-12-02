"""Turn generated function axioms into `opaque` declarations.

Usage: opaque_axioms.py <file.lean>...   (rewrites in place; also a module:
`to_opaque(text) -> (text, count)`, used by gen_deps.py / gen_funs_external.py)

A definition that mentions an `axiom` cannot be compiled, even when the axiom
is only reached through dead code (`log::trace!`, a `Debug` impl on an error
path): the whole call graph above it becomes noncomputable, and the test-vector
harness (`../Harness`) cannot run it. An `opaque` constant is logically the
same (nothing can be proved about its value) but compiles. Its runtime value
is `Stub.stub "<name>"` (MissingStdModels.lean): it prints the name of the
stub on stderr and fails. So calling it fails at runtime, with a trace, instead
of making every caller non-executable.

Only declarations whose type ends in `RustM _` (functions and constants of the
extraction) are rewritten: they are inhabited via `RustM_Inhabited`. Other
axioms (types `: Type`, trait instances, propositions) are kept.
"""
import re, sys

DECL = re.compile(r'^axiom\b', re.M)


def _type_part(decl):
    """The type of `axiom name binders : type` (text after the first `:` at
    bracket depth 0)."""
    depth = 0
    for i, c in enumerate(decl):
        if c in '([{⦃':
            depth += 1
        elif c in ')]}⦄':
            depth -= 1
        elif c == ':' and depth == 0 and decl[i + 1:i + 2] != '=':
            return decl[i + 1:]
    return None


def _codomain(ty):
    """The last component of `A → B → C` at bracket depth 0."""
    depth, last = 0, 0
    for i, c in enumerate(ty):
        if c in '([{⦃':
            depth += 1
        elif c in ')]}⦄':
            depth -= 1
        elif c == '→' and depth == 0:
            last = i + 1
    return ty[last:].strip()


def to_opaque(text):
    out, n, pos = [], 0, 0
    for m in DECL.finditer(text):
        start = m.start()
        # the declaration runs until the next line that starts a new item
        nxt = re.search(r'\n(?=\S)', text[start:])
        end = start + nxt.start() if nxt else len(text)
        decl = text[start:end]
        ty = _type_part(decl[len('axiom'):])
        if ty is not None and re.match(r'RustM\b', _codomain(ty)):
            name = decl[len('axiom'):].split()[0]
            body = decl[len('axiom'):].rstrip('\n')
            out.append(text[pos:start] + 'opaque' + body +
                       f' :=\n  Stub.stub "{name}"' + decl[len(decl.rstrip('\n')):])
            n += 1
        else:
            out.append(text[pos:end])
        pos = end
    out.append(text[pos:])
    return ''.join(out), n


if __name__ == '__main__':
    for f in sys.argv[1:]:
        t, n = to_opaque(open(f).read())
        open(f, 'w').write(t)
        print(f'{f}: {n} axioms -> opaque')
