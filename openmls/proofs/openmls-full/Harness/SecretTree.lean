/- `test_vectors/secret-tree.json`: same checks as the Rust
`tree::tests_and_kats::kats::secret_tree::run_test_vector`. The sender-data key and
nonce are derived from `sender_data_secret` and `ciphertext`; then, for every
leaf and every listed generation, a fresh secret tree is built and ratcheted
(handshake and application ratchet in lockstep, as the Rust loop) until the
generation is reached, and key and nonce of both ratchets are compared.
Ciphersuites the provider does not support are skipped (as in Rust). -/
import Harness.Common
import OpenmlsFull.Extraction.Funs
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls

namespace Harness.SecretTree

def treeSize (n : Nat) := binary_tree.array_representation.treemath.TreeSize.new (u32 n)
def leafIndex (n : Nat) := binary_tree.array_representation.treemath.LeafNodeIndex.new (u32 n)

/-- Ratchet until `generation`; returns (application (key, nonce), handshake (key, nonce)). -/
partial def ratchetTo {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T)
    (cs : openmls_traits.types.Ciphersuite) (st : tree.secret_tree.SecretTree)
    (idx : Nat) (generation : Nat) :
    Except String ((ciphersuite.aead.AeadKey × ciphersuite.aead.AeadNonce) ×
      (ciphersuite.aead.AeadKey × ciphersuite.aead.AeadNonce)) := do
  let li ← run (leafIndex idx)
  let (r, st) ← run (tree.secret_tree.SecretTree.secret_for_encryption C st cs crypto li
    tree.secret_tree.SecretType.HandshakeSecret)
  let hs ← match r with | core.result.Result.Ok x => pure x | .Err _ => throw "secret_for_encryption (handshake): Err"
  let (r, st) ← run (tree.secret_tree.SecretTree.secret_for_encryption C st cs crypto li
    tree.secret_tree.SecretType.ApplicationSecret)
  let app ← match r with | core.result.Result.Ok x => pure x | .Err _ => throw "secret_for_encryption (application): Err"
  if hs.1.val == generation then pure (app.2, hs.2)
  else if generation < hs.1.val then throw s!"generation {generation} skipped"
  else ratchetTo C crypto cs st idx generation

def element {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T)
    (cs : openmls_traits.types.Ciphersuite) (j : Json) : ExceptT String (StateM Nat) Unit := do
  let sd ← lift' (j.getObjVal? "sender_data")
  let sender : schedule.SenderDataSecret := { secret := ← lift' (secretField sd "sender_data_secret") }
  let ciphertext ← lift' (sliceField sd "ciphertext")
  let k ← lift' (unwrapRes "derive_aead_key"
    (schedule.SenderDataSecret.derive_aead_key C sender crypto cs ciphertext))
  expectEq "sender_data key" (← lift' (secretVLBytes k.value)) (← lift' (hexField sd "key"))
  let n ← lift' (unwrapRes "derive_aead_nonce"
    (schedule.SenderDataSecret.derive_aead_nonce C sender cs crypto ciphertext))
  expectEq "sender_data nonce" (nonceBytes n ) (← lift' (hexField sd "nonce"))
  let leaves ← lift' ((← lift' (j.getObjVal? "leaves")).getArr?)
  for h : li in [0:leaves.size] do
    let gens ← lift' (leaves[li].getArr?)
    for g in gens do
      let generation ← lift' (natField g "generation")
      let enc : schedule.EncryptionSecret := { secret := ← lift' (secretField j "encryption_secret") }
      let st ← lift' (run (tree.secret_tree.SecretTree.new enc (← lift' (run (treeSize leaves.size)))
        (← lift' (run (leafIndex li)))))
      let (app, hs) ← lift' (ratchetTo C crypto cs st li generation)
      expectEq s!"leaf {li} gen {generation} application_key" (← lift' (secretVLBytes app.1.value))
        (← lift' (hexField g "application_key"))
      expectEq s!"leaf {li} gen {generation} application_nonce" (nonceBytes app.2 )
        (← lift' (hexField g "application_nonce"))
      expectEq s!"leaf {li} gen {generation} handshake_key" (← lift' (secretVLBytes hs.1.value))
        (← lift' (hexField g "handshake_key"))
      expectEq s!"leaf {li} gen {generation} handshake_nonce" (nonceBytes hs.2 )
        (← lift' (hexField g "handshake_nonce"))

def main {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T) (path : String) :
    IO Bool := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let elems ← IO.ofExcept j.getArr?
  let mut o : Outcome := { label := "secret-tree" }
  let mut skippedSuites : List Nat := []
  for h : i in [0:elems.size] do
    traceElement "secret-tree" i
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

end Harness.SecretTree
