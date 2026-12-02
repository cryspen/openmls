/- `test_vectors/welcome.json`: same checks as the Rust
`group::mls_group::tests_and_kats::kats::welcome::run_test_vector`: decode the key
package and the Welcome, find the encrypted group secrets of the key package
(`hash_ref`), decrypt them with `init_priv` (HPKE), run the key schedule on the joiner
secret (no PSKs), derive the welcome key and nonce, decrypt the GroupInfo, verify its
signature with `signer_pub`, then recompute the confirmation tag from the epoch
secrets and compare it with the one in the GroupInfo.

Differences from the Rust runner (see README "Fidelity"):
 * the test-only `From<KeyPackageIn> for KeyPackage` (and its `LeafNodeIn`,
   `KeyPackageTbsIn` and `Extensions::coerce` parts) is rebuilt field by field;
 * the key package bundle is not written to a storage provider (`write_key_package`):
   the runner never reads it back; `load_psks` gets the minimal PSK storage;
 * `GroupContext::clone` (cycle-broken, opaque in the extraction) is the identity: the
   clone of an immutable value is only used to serialize it;
 * `VerifiableGroupInfo::verify` (cycle-broken, opaque) is replaced by the trait default
   `verify_no_out` of the extracted code on the extracted `Verifiable` instance (payload
   serialization, label, `verify_signature`), followed by the construction of the
   `GroupInfo` that Rust `verify` does after it (3 lines, re-written here).
Ciphersuites the provider does not support are skipped (as in Rust). -/
import Harness.Common
import Harness.SecretTree
import Harness.PskStorage
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls

namespace Harness.Welcome

def asRef := core.Slice.Insts.CoreConvertAsRefSlice Std.U8

def decodeMessage (input : Slice Std.U8) : Except String framing.message_in.MlsMessageIn :=
  unwrapRes "MlsMessageIn::tls_deserialize_exact"
    (tls_codec.Deserialize.tls_deserialize_exact.default
      framing.message_in.MlsMessageIn.Insts.Tls_codecDeserialize asRef input)

/-- The test-only `KeyPackage::from(KeyPackageIn)`. -/
def keyPackageOfIn (k : key_packages.key_package_in.KeyPackageIn) : key_packages.KeyPackage :=
  let p := k.payload
  .mk (.mk p.protocol_version p.ciphersuite p.init_key
        (.mk p.leaf_node.payload p.leaf_node.signature)
        ⟨p.extensions.unique, ⟨⟩⟩)
    k.signature .None

def element {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T)
    (crypto : T) (store : PskStorage.Store) (cs : openmls_traits.types.Ciphersuite) (j : Json) :
    ExceptT String (StateM Nat) Unit := do
  let initPriv : openmls_traits.types.HpkePrivateKey := ⟨← lift' (vecField j "init_priv")⟩
  let signerPub ← lift' (run (ciphersuite.signature.OpenMlsSignaturePublicKey.from_signature_key
    ⟨⟨← lift' (vecField j "signer_pub")⟩⟩
    (← lift' (run (openmls_traits.types.Ciphersuite.signature_algorithm cs)))))
  let keyPackage ← lift' (do
    match (← decodeMessage (← sliceField j "key_package")).body with
    | .KeyPackage k => pure (keyPackageOfIn k)
    | _ => throw "Expected MLSMessage.wire_format == mls_key_package.")
  let welcome ← lift' (do
    match (← decodeMessage (← sliceField j "welcome")).body with
    | .Welcome w => pure w
    | _ => throw "Expected MLSMessage.wire_format == mls_welcome.")
  modify (· + 1)  -- both messages decode
  -- Identify the entry in `welcome.secrets` corresponding to `key_package`.
  let hashRef ← lift' (unwrapRes "KeyPackage::hash_ref"
    (key_packages.KeyPackage.hash_ref C keyPackage crypto))
  let egs ← lift' (do
    match ← run (messages.Welcome.find_encrypted_group_secret welcome hashRef) with
    | .Some e => pure e
    | .None => throw "find_encrypted_group_secret: None")
  modify (· + 1)
  -- Decrypt the encrypted group secrets using `init_priv`.
  let ctx ← lift' (run (messages.Welcome.impl.encrypted_group_info welcome))
  let groupSecrets ← lift' (unwrapRes "GroupSecrets::try_from_ciphertext"
    (messages.GroupSecrets.try_from_ciphertext C initPriv egs.encrypted_group_secrets ctx
      welcome.cipher_suite crypto))
  modify (· + 1)
  -- PSK secret of an empty PSK list.
  let resStore ← lift' (run (schedule.psk.store.ResumptionPskStore.new ⟨BitVec.ofNat _ 1024⟩))
  let noPsks ← lift' (slice ([] : List schedule.psk.PreSharedKeyId))
  let loaded ← lift' (unwrapRes "load_psks"
    (schedule.psk.load_psks ⟨PskStorage.storageInst⟩ store resStore core.option.Option.None
      core.option.Option.None noPsks))
  let pskSecret ← lift' (unwrapRes "PskSecret::new"
    (schedule.psk.PskSecret.new C (core.borrow.Borrow.Blanket schedule.psk.PreSharedKeyId)
      crypto cs loaded))
  let ks ← lift' (unwrapRes "KeySchedule::init"
    (schedule.KeySchedule.init C welcome.cipher_suite crypto groupSecrets.joiner_secret pskSecret))
  -- Decrypt the encrypted group info.
  let ws ← lift' (unwrapRes "KeySchedule::welcome"
    (schedule.KeySchedule.welcome C ks crypto welcome.cipher_suite))
  let (welcomeKey, welcomeNonce) ← lift' (unwrapRes "derive_welcome_key_nonce"
    (schedule.WelcomeSecret.derive_welcome_key_nonce C ws crypto welcome.cipher_suite))
  let empty ← lift' (slice ([] : List Std.U8))
  let vgi ← lift' (unwrapRes "VerifiableGroupInfo::try_from_ciphertext"
    (messages.group_info.VerifiableGroupInfo.try_from_ciphertext C welcomeKey welcomeNonce ctx
      empty crypto))
  modify (· + 1)
  -- Verify the signature on the decrypted group info using `signer_pub`.
  -- Stand-in for the opaque `verify`: `verify_no_out`, then build the `GroupInfo`.
  let _ ← lift' (unwrapRes "VerifiableGroupInfo::verify"
    (ciphersuite.signable.Verifiable.verify_no_out.default
      messages.group_info.VerifiableGroupInfo.Insts.OpenmlsCiphersuiteSignableVerifiableGroupInfo
      C vgi crypto signerPub))
  let groupInfo : messages.group_info.GroupInfo := .mk vgi.payload vgi.signature .None
  modify (· + 1)
  -- Verify the confirmation_tag in the decrypted group info.
  let gc ← lift' (run (messages.group_info.GroupInfo.group_context groupInfo))  -- clone = identity
  let gcBytes ← lift' (unwrapRes "GroupContext::tls_serialize_detached"
    (tls_codec.Serialize.tls_serialize_detached.default
      group.group_context.GroupContext.Insts.Tls_codecSerialize gc))
  let (r, ks) ← lift' (run (schedule.KeySchedule.add_context C ks crypto gcBytes))
  match r with | .Ok _ => pure () | .Err _ => throw "KeySchedule::add_context: Err"
  let (r, _ks) ← lift' (run (schedule.KeySchedule.epoch_secrets C ks crypto welcome.cipher_suite))
  let es := (← match r with | .Ok x => pure x | .Err _ => throw "KeySchedule::epoch_secrets: Err").epoch_secrets
  let (_, msgSecrets) ← lift' (run (schedule.EpochSecrets.split_secrets es gcBytes
    (← lift' (run (SecretTree.treeSize 8))) (← lift' (run (SecretTree.leafIndex 1)))))
  let cth ← lift' (run (group.group_context.GroupContext.impl.confirmed_transcript_hash gc))
  let ck ← lift' (run (schedule.message_secrets.MessageSecrets.impl.confirmation_key msgSecrets))
  let tag ← lift' (unwrapRes "ConfirmationKey::tag"
    (schedule.ConfirmationKey.tag C ck crypto welcome.cipher_suite cth))
  let want ← lift' (run (messages.group_info.GroupInfo.confirmation_tag groupInfo))
  let eq ← lift' (run (messages.ConfirmationTag.Insts.CoreCmpPartialEqConfirmationTag.eq tag want))
  if eq then modify (· + 1) else throw "confirmation tag mismatch"

def main {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T) (path : String) :
    IO Bool := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let elems ← IO.ofExcept j.getArr?
  let mut o : Outcome := { label := "welcome" }
  let mut skippedSuites : List Nat := []
  for h : i in [0:elems.size] do
    traceElement "welcome" i
    let e := elems[i]
    let csn ← IO.ofExcept (natField e "cipher_suite")
    match ciphersuiteOf csn with
    | some cs =>
      if supported C crypto cs then
        let store ← PskStorage.Store.new
        o := o.element i (element C crypto store cs e)
      else skippedSuites := csn :: skippedSuites
    | none => o := { o with failed := o.failed.push s!"element {i}: unknown ciphersuite {csn}" }
  if !skippedSuites.isEmpty then
    let msg := s!"{skippedSuites.length} elements with unsupported ciphersuites {skippedSuites.reverse.eraseDups}"
    o := { o with skipped := o.skipped.push msg }
  o.report

end Harness.Welcome
