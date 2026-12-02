/- A minimal in-memory `StorageProvider` for the PSK test vector.

Only `write_psk` and `psk` are implemented (they are all `PreSharedKeyId::store` and
`load_psks` call); every other method of the ~50 is a `Stub` that prints its name
on stderr and fails when reached. The methods are generic in marker types (`PskId`,
`PskBundle`), which have no runtime content, so the model casts them with
`unsafeCast`: sound here because openmls instantiates them with `Psk` and
`PskBundle` at these two methods (see `PreSharedKeyId::store` and `load_psks`);
the model must not be reused for other methods. The key is compared by the bytes of
the external PSK id (resumption PSKs are not stored by this vector). The store is
an `IO.Ref` (interior mutability: the Rust methods take `&self`), updated with
`unsafeBaseIO`. -/
import Harness.Common
import OpenmlsFull.Extraction.Funs
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls
open RustM
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 200000

namespace Harness.PskStorage

def debugUnit : core.fmt.Debug Unit := ⟨fun _ f => pure (.Ok (), f)⟩
def displayUnit : core.fmt.Display Unit := ⟨fun _ f => pure (.Ok (), f)⟩

/-- The PSKs by external PSK id (most recent first). -/
structure Store where
  ref : IO.Ref (List (List Nat × ciphersuite.secret.Secret))

def Store.new : IO Store := do pure ⟨← IO.mkRef []⟩

/-- Bytes of an external PSK id; `none` for a resumption PSK. -/
def pskKey : schedule.psk.Psk → Option (List Nat)
  | .External e =>
    match run (tls_codec.quic_vec.VLBytes.as_slice e.psk_id) with
    | .ok s => some (toNats s)
    | .error _ => none
  | .Resumption _ => none

/-- `write_psk` on the store (see the module doc for the casts). -/
unsafe def writePskImpl {PskId PskBundle : Type} (st : Store) (k : PskId) (b : PskBundle) :
    core.result.Result Unit Unit :=
  unsafeBaseIO (do
    let key := pskKey (unsafeCast k : schedule.psk.Psk)
    let bundle : schedule.psk.PskBundle := unsafeCast b
    match key with
    | some key =>
      st.ref.modify fun l => (key, bundle.secret) :: l.filter (·.1 != key)
      pure (core.result.Result.Ok ())
    | none => pure (core.result.Result.Err ()))

@[implemented_by writePskImpl]
def writePsk {PskId PskBundle : Type} (_ : Store) (_ : PskId) (_ : PskBundle) :
    core.result.Result Unit Unit := .Err ()

/-- `psk` on the store. -/
unsafe def lookupPskImpl {PskBundle PskId : Type} (st : Store) (k : PskId) :
    core.result.Result (Option PskBundle) Unit :=
  unsafeBaseIO (do
    match pskKey (unsafeCast k : schedule.psk.Psk) with
    | some key =>
      let l ← st.ref.get
      pure (core.result.Result.Ok
        ((l.find? (·.1 == key)).map fun p => (unsafeCast (schedule.psk.PskBundle.mk p.2) : PskBundle)))
    | none => pure (core.result.Result.Err ()))

@[implemented_by lookupPskImpl]
def lookupPsk {PskBundle PskId : Type} (_ : Store) (_ : PskId) :
    core.result.Result (Option PskBundle) Unit := .Err ()

/-- The storage provider (version 1). Stubs: all methods but `write_psk` and `psk`. -/
def storageInst : openmls_traits.storage.StorageProvider Store Unit 1#u16 where
  modeMaybeSyncInst := ⟨⟩
  corefmtDebugInst := debugUnit
  coreerrorErrorInst := ⟨displayUnit, debugUnit⟩
  modeMaybeSendInst := ⟨⟩
  version := ok 1#u16
  write_psk := fun {PskId PskBundle} _ _ st k b => ok (writePsk st k b)
  psk := fun {PskBundle PskId} _ _ st k => ok (lookupPsk st k)
  write_mls_join_config := Stub.stub "StorageProvider.write_mls_join_config (harness: PSK-only storage model)"
  append_own_leaf_node := Stub.stub "StorageProvider.append_own_leaf_node (harness: PSK-only storage model)"
  queue_proposal := Stub.stub "StorageProvider.queue_proposal (harness: PSK-only storage model)"
  write_tree := Stub.stub "StorageProvider.write_tree (harness: PSK-only storage model)"
  write_interim_transcript_hash := Stub.stub "StorageProvider.write_interim_transcript_hash (harness: PSK-only storage model)"
  write_context := Stub.stub "StorageProvider.write_context (harness: PSK-only storage model)"
  write_confirmation_tag := Stub.stub "StorageProvider.write_confirmation_tag (harness: PSK-only storage model)"
  write_group_state := Stub.stub "StorageProvider.write_group_state (harness: PSK-only storage model)"
  write_message_secrets := Stub.stub "StorageProvider.write_message_secrets (harness: PSK-only storage model)"
  write_resumption_psk_store := Stub.stub "StorageProvider.write_resumption_psk_store (harness: PSK-only storage model)"
  write_own_leaf_index := Stub.stub "StorageProvider.write_own_leaf_index (harness: PSK-only storage model)"
  write_group_epoch_secrets := Stub.stub "StorageProvider.write_group_epoch_secrets (harness: PSK-only storage model)"
  write_signature_key_pair := Stub.stub "StorageProvider.write_signature_key_pair (harness: PSK-only storage model)"
  write_encryption_key_pair := Stub.stub "StorageProvider.write_encryption_key_pair (harness: PSK-only storage model)"
  write_encryption_epoch_key_pairs := Stub.stub "StorageProvider.write_encryption_epoch_key_pairs (harness: PSK-only storage model)"
  write_key_package := Stub.stub "StorageProvider.write_key_package (harness: PSK-only storage model)"
  mls_group_join_config := Stub.stub "StorageProvider.mls_group_join_config (harness: PSK-only storage model)"
  own_leaf_nodes := Stub.stub "StorageProvider.own_leaf_nodes (harness: PSK-only storage model)"
  queued_proposal_refs := Stub.stub "StorageProvider.queued_proposal_refs (harness: PSK-only storage model)"
  queued_proposals := Stub.stub "StorageProvider.queued_proposals (harness: PSK-only storage model)"
  tree := Stub.stub "StorageProvider.tree (harness: PSK-only storage model)"
  group_context := Stub.stub "StorageProvider.group_context (harness: PSK-only storage model)"
  interim_transcript_hash := Stub.stub "StorageProvider.interim_transcript_hash (harness: PSK-only storage model)"
  confirmation_tag := Stub.stub "StorageProvider.confirmation_tag (harness: PSK-only storage model)"
  group_state := Stub.stub "StorageProvider.group_state (harness: PSK-only storage model)"
  message_secrets := Stub.stub "StorageProvider.message_secrets (harness: PSK-only storage model)"
  resumption_psk_store := Stub.stub "StorageProvider.resumption_psk_store (harness: PSK-only storage model)"
  own_leaf_index := Stub.stub "StorageProvider.own_leaf_index (harness: PSK-only storage model)"
  group_epoch_secrets := Stub.stub "StorageProvider.group_epoch_secrets (harness: PSK-only storage model)"
  signature_key_pair := Stub.stub "StorageProvider.signature_key_pair (harness: PSK-only storage model)"
  encryption_key_pair := Stub.stub "StorageProvider.encryption_key_pair (harness: PSK-only storage model)"
  encryption_epoch_key_pairs := Stub.stub "StorageProvider.encryption_epoch_key_pairs (harness: PSK-only storage model)"
  key_package := Stub.stub "StorageProvider.key_package (harness: PSK-only storage model)"
  remove_proposal := Stub.stub "StorageProvider.remove_proposal (harness: PSK-only storage model)"
  delete_own_leaf_nodes := Stub.stub "StorageProvider.delete_own_leaf_nodes (harness: PSK-only storage model)"
  delete_group_config := Stub.stub "StorageProvider.delete_group_config (harness: PSK-only storage model)"
  delete_tree := Stub.stub "StorageProvider.delete_tree (harness: PSK-only storage model)"
  delete_confirmation_tag := Stub.stub "StorageProvider.delete_confirmation_tag (harness: PSK-only storage model)"
  delete_group_state := Stub.stub "StorageProvider.delete_group_state (harness: PSK-only storage model)"
  delete_context := Stub.stub "StorageProvider.delete_context (harness: PSK-only storage model)"
  delete_interim_transcript_hash := Stub.stub "StorageProvider.delete_interim_transcript_hash (harness: PSK-only storage model)"
  delete_message_secrets := Stub.stub "StorageProvider.delete_message_secrets (harness: PSK-only storage model)"
  delete_all_resumption_psk_secrets := Stub.stub "StorageProvider.delete_all_resumption_psk_secrets (harness: PSK-only storage model)"
  delete_own_leaf_index := Stub.stub "StorageProvider.delete_own_leaf_index (harness: PSK-only storage model)"
  delete_group_epoch_secrets := Stub.stub "StorageProvider.delete_group_epoch_secrets (harness: PSK-only storage model)"
  clear_proposal_queue := Stub.stub "StorageProvider.clear_proposal_queue (harness: PSK-only storage model)"
  delete_signature_key_pair := Stub.stub "StorageProvider.delete_signature_key_pair (harness: PSK-only storage model)"
  delete_encryption_key_pair := Stub.stub "StorageProvider.delete_encryption_key_pair (harness: PSK-only storage model)"
  delete_encryption_epoch_key_pairs := Stub.stub "StorageProvider.delete_encryption_epoch_key_pairs (harness: PSK-only storage model)"
  delete_key_package := Stub.stub "StorageProvider.delete_key_package (harness: PSK-only storage model)"
  delete_psk := Stub.stub "StorageProvider.delete_psk (harness: PSK-only storage model)"

/-- Provider bundling a crypto value, a rand value and the PSK store. -/
structure Provider (T R : Type) where
  crypto : T
  rand : R
  store : Store

/-- `openmls_traits::OpenMlsProvider` over `Provider`. -/
def providerInst {T R E : Type} (C : openmls_traits.crypto.OpenMlsCrypto T)
    (Rn : openmls_traits.random.OpenMlsRand R E) :
    openmls_traits.OpenMlsProvider (Provider T R) T R Store E Unit where
  cryptoOpenMlsCryptoInst := C
  randomOpenMlsRandInst := Rn
  storageStorageProviderSelf_StorageProviderSelf_Clause2_Error1Inst := storageInst
  storage := fun p => ok p.store
  crypto := fun p => ok p.crypto
  rand := fun p => ok p.rand

/-- `openmls::storage::OpenMlsProvider` over `Provider`. -/
def openMlsProviderInst {T R E : Type} (C : openmls_traits.crypto.OpenMlsCrypto T)
    (Rn : openmls_traits.random.OpenMlsRand R E) :
    storage.OpenMlsProvider (Provider T R) Store Unit T R E Unit where
  openmls_traitsOpenMlsProviderInst := providerInst C Rn
  StorageProviderInst := ⟨storageInst⟩
  coreerrorErrorInst := ⟨displayUnit, debugUnit⟩

end Harness.PskStorage
