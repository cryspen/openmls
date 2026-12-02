/- `test_vectors/psk_secret.json`: same checks as the Rust
`schedule::tests_and_kats::kats::psk_secret::run_test_vector`. Each PSK of an element
is stored (`PreSharedKeyId::store`) in a minimal storage provider
(`PskStorage.lean`), then `load_psks` and `PskSecret::new` give the PSK secret, which
is compared with `psk_secret`. `PreSharedKeyId::new_with_nonce` is test-only (not
extracted): a structure literal. Ciphersuites the provider does not support are
skipped (as in Rust). -/
import Harness.PskStorage
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls

namespace Harness.PskSecret

/-- The `PreSharedKeyId` of a PSK element (external PSK, given nonce). -/
def pskId (p : Json) : Except String schedule.psk.PreSharedKeyId := do
  let ext ← run (schedule.psk.ExternalPsk.new (← vecField p "psk_id"))
  let nonce ← run (core.convert.Into.Blanket.into
    tls_codec.quic_vec.VLBytes.Insts.CoreConvertFromVecU8 (← vecField p "psk_nonce"))
  pure { psk := schedule.psk.Psk.External ext, psk_nonce := nonce }

def element {T R E : Type} (C : openmls_traits.crypto.OpenMlsCrypto T)
    (Rn : openmls_traits.random.OpenMlsRand R E) (crypto : T) (rand : R)
    (store : PskStorage.Store) (cs : openmls_traits.types.Ciphersuite) (j : Json) :
    ExceptT String (StateM Nat) Unit := do
  let provider : PskStorage.Provider T R := ⟨crypto, rand, store⟩
  let psks ← lift' ((← lift' (j.getObjVal? "psks")).getArr?)
  let mut ids : List schedule.psk.PreSharedKeyId := []
  for p in psks do
    let id ← lift' (pskId p)
    let _ ← lift' (unwrapRes "PreSharedKeyId::store"
      (schedule.psk.PreSharedKeyId.store (PskStorage.openMlsProviderInst C Rn) id provider
        (← lift' (sliceField p "psk"))))
    ids := ids ++ [id]
  let resStore ← lift' (run (schedule.psk.store.ResumptionPskStore.new ⟨BitVec.ofNat _ 1024⟩))
  let idSlice ← lift' (slice ids)
  let loaded ← lift' (unwrapRes "load_psks"
    (schedule.psk.load_psks ⟨PskStorage.storageInst⟩ store resStore core.option.Option.None
      core.option.Option.None idSlice))
  let secret ← lift' (unwrapRes "PskSecret::new"
    (schedule.psk.PskSecret.new C (core.borrow.Borrow.Blanket schedule.psk.PreSharedKeyId)
      crypto cs loaded))
  expectEq "psk_secret" (← lift' (secretBytes secret.secret)) (← lift' (hexField j "psk_secret"))

def main {T R E : Type} (C : openmls_traits.crypto.OpenMlsCrypto T)
    (Rn : openmls_traits.random.OpenMlsRand R E) (crypto : T) (rand : R) (path : String) :
    IO Bool := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let elems ← IO.ofExcept j.getArr?
  let mut o : Outcome := { label := "psk_secret" }
  let mut skippedSuites : List Nat := []
  for h : i in [0:elems.size] do
    traceElement "psk_secret" i
    let e := elems[i]
    let csn ← IO.ofExcept (natField e "cipher_suite")
    match ciphersuiteOf csn with
    | some cs =>
      if supported C crypto cs then
        let store ← PskStorage.Store.new
        o := o.element i (element C Rn crypto rand store cs e)
      else skippedSuites := csn :: skippedSuites
    | none => o := { o with failed := o.failed.push s!"element {i}: unknown ciphersuite {csn}" }
  if !skippedSuites.isEmpty then
    let msg := s!"{skippedSuites.length} elements with unsupported ciphersuites {skippedSuites.reverse.eraseDups}"
    o := { o with skipped := o.skipped.push msg }
  o.report

end Harness.PskSecret
