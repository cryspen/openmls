/- `test_vectors/crypto-basics.json`: same checks as the Rust
`ciphersuite::tests_and_kats::kat_crypto_basics::run_test_vector`: ref_hash,
expand_with_label, derive_secret, sign_with_label (verify the vector's signature, sign,
verify the own signature), encrypt_with_label (decrypt the vector's ciphertext, encrypt,
decrypt the own ciphertext) and derive_tree_secret.
The test-only `ParsedSignWithLabel` / `MySignature` / `SignatureKeyPair` are rebuilt here:
`ParsedSignWithLabel` with `Signable` / `Verifiable` instances, `MySignature` (the
`Signature` itself) with its `SignedStruct` instance, the key pair as a
`Harness.Crypto.HarnessSigner`.
FIDELITY: `Verifiable::verify` of `ParsedSignWithLabel` is the Rust test's own
`verify_no_out(..)?; Ok(())`, so it is the trait default `verify_no_out.default` of the
extracted code, as in Rust (no cycle-broken stand-in involved here).
Ciphersuites the provider does not support are skipped (as in Rust). -/
import Harness.Common
import Harness.Crypto
import OpenmlsFull.Extraction.Funs
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls

namespace Harness.CryptoBasics

/-- `ParsedSignWithLabel` (the key is passed to `sign` separately). -/
structure Parsed where
  content : alloc.vec.Vec Std.U8
  label : Str
  signature : ciphersuite.signature.Signature

def strOf (s : String) : Str :=
  if h : s.toByteArray.size ≤ U32.max then toStr s h else toStr "label too long"

def signedStruct : ciphersuite.signable.SignedStruct ciphersuite.signature.Signature Parsed :=
  ⟨fun _ sg _ => pure sg⟩

def signable0 : ciphersuite.signable.Signable Parsed ciphersuite.signature.Signature where
  unsigned_payload := fun p => pure (.Ok p.content)
  label := fun p => pure p.label
  sign := fun {_} _ _ _ _ => pure (.Err .SigningError)

/-- `sign` is the trait default, as in Rust. -/
def signable : ciphersuite.signable.Signable Parsed ciphersuite.signature.Signature :=
  { signable0 with
    sign := fun {_} sInst signer p k =>
      ciphersuite.signable.Signable.sign.default signable0 sInst signer p k }

def verifiable0 : ciphersuite.signable.Verifiable Parsed Unit where
  VerifiedStructInst := ⟨⟩
  unsigned_payload := fun p => pure (.Ok p.content)
  signature := fun p => pure p.signature
  label := fun p => pure p.label
  verify := fun {_} _ _ _ _ => pure (.Err .VerificationError)
  verify_no_out := fun {_} _ _ _ _ => pure (.Err .VerificationError)

/-- `verify` = `verify_no_out()?; Ok(())`, as in the Rust test code. -/
def verifiable : ciphersuite.signable.Verifiable Parsed Unit :=
  { verifiable0 with
    verify_no_out := fun {_} C p crypto pk =>
      ciphersuite.signable.Verifiable.verify_no_out.default verifiable0 C p crypto pk
    verify := fun {_} C p crypto pk => do
      let r ← ciphersuite.signable.Verifiable.verify_no_out.default verifiable0 C p crypto pk
      match r with
      | core.result.Result.Ok _ => pure (core.result.Result.Ok ())
      | core.result.Result.Err e => pure (core.result.Result.Err e) }

def element {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T)
    (cs : openmls_traits.types.Ciphersuite) (j : Json) : ExceptT String (StateM Nat) Unit := do
  let scheme ← lift' (run (openmls_traits.types.Ciphersuite.signature_algorithm cs))
  -- ref_hash
  let rh ← lift' (j.getObjVal? "ref_hash")
  let label ← lift' ((← lift' (rh.getObjVal? "label")).getStr?)
  let value ← lift' (sliceField rh "value")
  let out ← lift' (unwrapRes "HashReference::new"
    (ciphersuite.hash_ref.HashReference.new C value cs crypto
      (← lift' (bytes (label.toUTF8.toList.map UInt8.toNat)))))
  expectEq "ref_hash" (toNats out.value.vec) (← lift' (hexField rh "out"))
  -- expand_with_label
  let ew ← lift' (j.getObjVal? "expand_with_label")
  let label ← lift' ((← lift' (ew.getObjVal? "label")).getStr?)
  let out ← lift' (unwrapRes "kdf_expand_label"
    (ciphersuite.secret.Secret.kdf_expand_label C (← lift' (secretField ew "secret")) crypto cs
      (strOf label) (← lift' (sliceField ew "context"))
      ⟨BitVec.ofNat _ (← lift' (natField ew "length"))⟩))
  expectEq "expand_with_label" (← lift' (secretBytes out)) (← lift' (hexField ew "out"))
  -- derive_secret
  let ds ← lift' (j.getObjVal? "derive_secret")
  let label ← lift' ((← lift' (ds.getObjVal? "label")).getStr?)
  let out ← lift' (unwrapRes "derive_secret"
    (ciphersuite.secret.Secret.derive_secret C (← lift' (secretField ds "secret")) crypto cs
      (strOf label)))
  expectEq "derive_secret" (← lift' (secretBytes out)) (← lift' (hexField ds "out"))
  -- sign_with_label
  let sw ← lift' (j.getObjVal? "sign_with_label")
  let label ← lift' ((← lift' (sw.getObjVal? "label")).getStr?)
  let content ← lift' (vecField sw "content")
  let sk := Harness.Crypto.sliceToBA (← lift' (sliceField sw "priv"))
  let pkBytes ← lift' (vecField sw "pub")
  let key : Harness.Crypto.HarnessSigner := ⟨scheme, sk⟩
  let sigVec ← lift' (vecField sw "signature")
  let parsed : Parsed := ⟨content, strOf label, ⟨⟨sigVec⟩⟩⟩
  let mySig ← lift' (unwrapRes "Signable::sign" (ciphersuite.signable.Signable.sign.default
    signable signedStruct Harness.Crypto.signerInst parsed key))
  let pk ← lift' (unwrapRes "OpenMlsSignaturePublicKey::new"
    (ciphersuite.signature.OpenMlsSignaturePublicKey.new ⟨pkBytes⟩ scheme))
  let _ ← lift' (unwrapRes "verify (vector signature)"
    (ciphersuite.signable.Verifiable.verify_no_out.default verifiable C parsed crypto pk))
  modify (· + 1)
  let _ ← lift' (unwrapRes "verify (own signature)"
    (ciphersuite.signable.Verifiable.verify_no_out.default verifiable C
      { parsed with signature := mySig } crypto pk))
  modify (· + 1)
  -- encrypt_with_label
  let ew ← lift' (j.getObjVal? "encrypt_with_label")
  let label ← lift' ((← lift' (ew.getObjVal? "label")).getStr?)
  let context ← lift' (sliceField ew "context")
  let plaintext ← lift' (sliceField ew "plaintext")
  let priv ← lift' (sliceField ew "priv")
  let ct : openmls_traits.types.HpkeCiphertext :=
    ⟨⟨← lift' (vecField ew "kem_output")⟩, ⟨← lift' (vecField ew "ciphertext")⟩⟩
  let dec ← lift' (unwrapRes "decrypt_with_label"
    (ciphersuite.hpke.decrypt_with_label C priv (strOf label) context ct cs crypto))
  expectEq "decrypt_with_label (vector)" (toNats dec) (toNats plaintext)
  let my ← lift' (unwrapRes "encrypt_with_label"
    (ciphersuite.hpke.encrypt_with_label C (← lift' (sliceField ew "pub")) (strOf label) context
      plaintext cs crypto))
  let dec ← lift' (unwrapRes "decrypt_with_label (own)"
    (ciphersuite.hpke.decrypt_with_label C priv (strOf label) context my cs crypto))
  expectEq "decrypt_with_label (own)" (toNats dec) (toNats plaintext)
  -- derive_tree_secret
  let dt ← lift' (j.getObjVal? "derive_tree_secret")
  let label ← lift' ((← lift' (dt.getObjVal? "label")).getStr?)
  let out ← lift' (unwrapRes "derive_tree_secret"
    (tree.secret_tree.derive_tree_secret C cs (← lift' (secretField dt "secret")) (strOf label)
      (u32 (← lift' (natField dt "generation")))
      ⟨BitVec.ofNat _ (← lift' (natField dt "length"))⟩ crypto))
  expectEq "derive_tree_secret" (← lift' (secretBytes out)) (← lift' (hexField dt "out"))

def main {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T) (path : String) :
    IO Bool := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let elems ← IO.ofExcept j.getArr?
  let mut o : Outcome := { label := "crypto-basics" }
  let mut skippedSuites : List Nat := []
  for h : i in [0:elems.size] do
    traceElement "crypto-basics" i
    let e := elems[i]
    let csn ← IO.ofExcept (natField e "cipher_suite")
    match ciphersuiteOf csn with
    | some cs =>
      if supported C crypto cs then o := o.element i (element C crypto cs e)
      else skippedSuites := csn :: skippedSuites
    | none => o := { o with failed := o.failed.push s!"element {i}: unknown ciphersuite {csn}" }
  if !skippedSuites.isEmpty then
    let msg := s!"{skippedSuites.length} elements with unsupported ciphersuites {skippedSuites.reverse.eraseDups}"
    o := { o with skipped := o.skipped.push msg }
  o.report

end Harness.CryptoBasics
