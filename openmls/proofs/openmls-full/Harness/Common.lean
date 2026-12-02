/- Helpers shared by the test-vector drivers that use a crypto provider: JSON
fields as bytes, ciphersuite code points, `Result` unwrapping, per-element
timing and skip bookkeeping. Nothing here depends on a concrete crypto
instance: the drivers take an `OpenMlsCrypto T` structure and a value of `T`. -/
import Lean.Data.Json
import Harness.Bytes
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls

namespace Harness

/-- Field `k` of a JSON object, hex decoded, as bytes (naturals). -/
def hexField (j : Json) (k : String) : Except String (List Nat) := do
  unhex (← (← j.getObjVal? k).getStr?)

/-- Same, as a slice of `U8`. -/
def sliceField (j : Json) (k : String) : Except String (Slice Std.U8) := do
  bytes (← hexField j k)

/-- Same, as a `Vec<u8>` (a `Vec` is a slice here). -/
def vecField (j : Json) (k : String) : Except String (alloc.vec.Vec Std.U8) := do
  vec ((← hexField j k).map u8)

def natField (j : Json) (k : String) : Except String Nat := do
  (← j.getObjVal? k).getNat?

/-- The ciphersuites of RFC 9420 by code point (the Rust `Ciphersuite::try_from`). -/
def ciphersuiteOf : Nat → Option openmls_traits.types.Ciphersuite
  | 1 => some .MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519
  | 2 => some .MLS_128_DHKEMP256_AES128GCM_SHA256_P256
  | 3 => some .MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519
  | 4 => some .MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448
  | 5 => some .MLS_256_DHKEMP521_AES256GCM_SHA512_P521
  | 6 => some .MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448
  | 7 => some .MLS_256_DHKEMP384_AES256GCM_SHA384_P384
  | _ => none

/-- The payload of an `Ok`, or the error `what`. -/
def unwrapRes {α ε : Type} (what : String) (x : RustM (core.result.Result α ε)) :
    Except String α := do
  match ← run x with
  | .Ok a => pure a
  | .Err _ => throw s!"{what}: Err"

/-- Bytes of a secret value (`SecretVLBytes`). -/
def secretVLBytes (v : tls_codec.quic_vec.secret_bytes.SecretVLBytes) :
    Except String (List Nat) := do
  pure (toNats (← run (tls_codec.quic_vec.secret_bytes.SecretVLBytes.as_slice v)))

/-- Bytes of an AEAD nonce (`Array U8 12`). -/
def nonceBytes (n : ciphersuite.aead.AeadNonce) : List Nat := n.val.map (·.val)

def secretBytes (s : ciphersuite.secret.Secret) : Except String (List Nat) :=
  secretVLBytes s.value

/-- `Secret::from_slice` of a hex field. -/
def secretField (j : Json) (k : String) : Except String ciphersuite.secret.Secret := do
  run (ciphersuite.secret.Secret.from_slice (← sliceField j k))

/-- Whether the crypto provider supports the ciphersuite (Rust: `supported_ciphersuites()
contains`; `supports` is Ok exactly for these). -/
def supported {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T)
    (cs : openmls_traits.types.Ciphersuite) : Bool :=
  match run (C.supports crypto cs) with
  | .ok (.Ok _) => true
  | _ => false

/- One element of a vector runs in `ExceptT String (StateM Nat)`: the state counts the
passed checks, the first mismatch aborts the element (like a Rust `assert!`). -/

/-- Hex rendering of bytes (for mismatch messages). -/
def hexOfNats (l : List Nat) : String :=
  String.join (l.map fun b => String.ofList [Nat.digitChar (b / 16), Nat.digitChar (b % 16)])

/-- Compare two byte lists; counts one passed check. -/
def expectEq (what : String) (got want : List Nat) : ExceptT String (StateM Nat) Unit := do
  if got == want then modify (· + 1)
  else throw s!"{what} mismatch: got {hexOfNats got}, expected {hexOfNats want}"

def lift' {α : Type} (x : Except String α) : ExceptT String (StateM Nat) α :=
  match x with
  | .ok a => pure a
  | .error e => throw e

/-- Run `body` (one vector element) and update the outcome; `skip` elements are only counted. -/
def Outcome.element (o : Outcome) (idx : Nat) (body : ExceptT String (StateM Nat) Unit) : Outcome :=
  let (r, n) := (body.run).run 0
  match r with
  | .ok _ => { o with passed := o.passed + n }
  | .error e => { o with passed := o.passed + n, failed := o.failed.push s!"element {idx}: {e}" }

/-- Wall time of an `IO` action in seconds, printed with `label`. -/
def timed {α : Type} (label : String) (act : IO α) : IO α := do
  let t0 ← IO.monoMsNow
  let r ← act
  let t1 ← IO.monoMsNow
  IO.println s!"{label}: {(t1 - t0 : Nat).toFloat / 1000.0} s"
  pure r

/-- With `HARNESS_TRACE` set, writes a marker line on stderr before each element, to
tell which `[stub] … called` lines of stderr belong to which element. -/
def traceElement (vector : String) (idx : Nat) : IO Unit := do
  if (← IO.getEnv "HARNESS_TRACE").isSome then
    IO.eprintln s!"[harness] {vector} element {idx}"

end Harness
