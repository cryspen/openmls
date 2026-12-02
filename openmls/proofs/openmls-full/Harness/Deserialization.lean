/- `test_vectors/deserialization.json`: variable-length byte vectors
(`tls_codec::VLBytes`, QUIC varint length header). Same checks as the Rust
`kat_vl::run_test_vector`: a header followed by `length` zero bytes must
deserialize (exactly, `tls_deserialize_exact`) to a vector of `length` bytes.

This exercises the tls_codec extraction (TlsCodec project), as openmls does. -/
import Lean.Data.Json
import Harness.Bytes
import OpenmlsFull.Extraction.Funs
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

namespace Harness.Deserialization

/-- Default longest payload actually built. The last vector element has length
2^30 - 1 (Rust allocates 1 GiB), out of reach of a `List`-based `Vec`; and the
`Read` model of byte slices is slow on long inputs (see README). -/
def defaultMaxLen : Nat := 1 <<< 16

def runOne (maxLen : Nat) (o : Outcome) (j : Json) : Except String Outcome := do
  let header ← unhex (← (← j.getObjVal? "vlbytes_header").getStr?)
  let len ← (← j.getObjVal? "length").getNat?
  if len > maxLen then
    return { o with skipped := o.skipped.push s!"length {len}" }
  let input ← bytes (header ++ List.replicate len 0)
  let r ← run (tls_codec.Deserialize.tls_deserialize_exact.default
    tls_codec.quic_vec.VLBytes.Insts.Tls_codecDeserialize
    (core.Slice.Insts.CoreConvertAsRefSlice Std.U8) input)
  match r with
  | .Err e => return o.check false s!"length {len}: deserialization error"
  | .Ok v =>
    let s ← run (tls_codec.quic_vec.VLBytes.as_slice v)
    return o.check (s.val.length == len) s!"length {len}: got {s.val.length}"

def main (path : String) (maxLen : Nat := defaultMaxLen) : IO Bool := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let mut o : Outcome := { label := "deserialization" }
  for v in ← IO.ofExcept j.getArr? do
    let t0 ← IO.monoMsNow
    match runOne maxLen o v with
    | .ok o' => o := o'
    | .error e => o := o.check false s!"error: {e}"
    let t1 ← IO.monoMsNow
    if t1 - t0 > 1000 then IO.println s!"  (element {v.compress}: {t1 - t0} ms)"
  o.report

end Harness.Deserialization
