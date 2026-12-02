/- `Clone::clone` of the plain data types (extensions, credentials, keys, ...).
All clones are total and return their argument: stated as `clone_eq` (and `.pf`). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
set_option linter.deprecated.syntax false
set_option linter.ambiguousOpen false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace openmls

/-- Panic freedom from a pure equation `f args = ok r`. -/
macro "pf_of_eq " h:term : tactic => `(tactic| exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, $h, trivial⟩)

theorem vec_u8_clone_eq (v : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.Insts.CoreCloneClone.clone core.U8.Insts.CoreCloneClone v = ok v := by
  have h := alloc.vec.Vec.Insts.CoreCloneClone.clone_u8_spec v
  obtain ⟨r, hr, hrv⟩ := Aeneas.Std.triple_iff_exists_ok.1 h
  rw [hr]; congr 1
  exact Slice.ext _ _ hrv

/-- `Vec::clone` is the identity when the element clone is. -/
theorem vec_clone_id {T : Type _} (inst : core.clone.Clone T) (v : alloc.vec.Vec T)
    (h : ∀ x ∈ (v : Slice T).val, inst.clone x = ok x) :
    alloc.vec.Vec.Insts.CoreCloneClone.clone inst v = ok v := by
  obtain ⟨r, hr, hrv⟩ := vec_clone_yields inst id v (by simpa using h)
  rw [hr]; congr 1
  exact Slice.ext _ _ (by simpa using hrv)

theorem vlbytes_clone_eq (x : tls_codec.quic_vec.VLBytes) :
    tls_codec.quic_vec.VLBytes.Insts.CoreCloneClone.clone x = ok x := by
  unfold tls_codec.quic_vec.VLBytes.Insts.CoreCloneClone.clone
  simp [vec_u8_clone_eq]

theorem UnknownExtension.clone_eq (x : extensions.UnknownExtension) :
    extensions.UnknownExtension.Insts.CoreCloneClone.clone x = ok x := by
  unfold extensions.UnknownExtension.Insts.CoreCloneClone.clone
  simp [vec_u8_clone_eq]


theorem SignaturePublicKey.clone_eq (x : ciphersuite.signature.SignaturePublicKey) :
    ciphersuite.signature.SignaturePublicKey.Insts.CoreCloneClone.clone x = ok x := by
  simp [ciphersuite.signature.SignaturePublicKey.Insts.CoreCloneClone.clone, vlbytes_clone_eq]

theorem Credential.clone_eq (x : credentials.Credential) :
    credentials.Credential.Insts.CoreCloneClone.clone x = ok x := by
  simp [credentials.Credential.Insts.CoreCloneClone.clone, credentials.CredentialType.Insts.CoreCloneClone.clone, vlbytes_clone_eq]

theorem ExternalSender.clone_eq (x : extensions.external_sender_extension.ExternalSender) :
    extensions.external_sender_extension.ExternalSender.Insts.CoreCloneClone.clone x = ok x := by
  simp [extensions.external_sender_extension.ExternalSender.Insts.CoreCloneClone.clone,
    SignaturePublicKey.clone_eq, Credential.clone_eq]

theorem ApplicationIdExtension.clone_eq (x : extensions.application_id_extension.ApplicationIdExtension) :
    extensions.application_id_extension.ApplicationIdExtension.Insts.CoreCloneClone.clone x = ok x := by
  simp [extensions.application_id_extension.ApplicationIdExtension.Insts.CoreCloneClone.clone, vlbytes_clone_eq]

theorem ExternalPubExtension.clone_eq (x : extensions.external_pub_extension.ExternalPubExtension) :
    extensions.external_pub_extension.ExternalPubExtension.Insts.CoreCloneClone.clone x = ok x := by
  simp [extensions.external_pub_extension.ExternalPubExtension.Insts.CoreCloneClone.clone, vlbytes_clone_eq]

theorem RatchetTreeExtension.clone_eq (x : extensions.ratchet_tree_extension.RatchetTreeExtension) :
    extensions.ratchet_tree_extension.RatchetTreeExtension.Insts.CoreCloneClone.clone x = ok x := by
  simp [extensions.ratchet_tree_extension.RatchetTreeExtension.Insts.CoreCloneClone.clone, vlbytes_clone_eq]

theorem EncryptionKey.clone_eq (x : treesync.node.encryption_keys.EncryptionKey) :
    treesync.node.encryption_keys.EncryptionKey.Insts.CoreCloneClone.clone x = ok x := by
  simp [treesync.node.encryption_keys.EncryptionKey.Insts.CoreCloneClone.clone, vlbytes_clone_eq]

theorem RequiredCapabilitiesExtension.clone_eq (x : extensions.required_capabilities.RequiredCapabilitiesExtension) :
    extensions.required_capabilities.RequiredCapabilitiesExtension.Insts.CoreCloneClone.clone x = ok x := by
  unfold extensions.required_capabilities.RequiredCapabilitiesExtension.Insts.CoreCloneClone.clone
  rw [vec_clone_id _ _ (fun y _ => rfl), vec_clone_id _ _ (fun y _ => rfl), vec_clone_id _ _ (fun y _ => rfl)]
  simp

theorem Extension.clone_eq (x : extensions.Extension) :
    extensions.Extension.Insts.CoreCloneClone.clone x = ok x := by
  unfold extensions.Extension.Insts.CoreCloneClone.clone
  cases x <;> simp [ApplicationIdExtension.clone_eq, RatchetTreeExtension.clone_eq,
    RequiredCapabilitiesExtension.clone_eq, ExternalPubExtension.clone_eq, UnknownExtension.clone_eq,
    extensions.last_resort.LastResortExtension.Insts.CoreCloneClone.clone,
    core.U16.Insts.CoreCloneClone.clone]
  rename_i v
  rw [vec_clone_id _ _ (fun y _ => ExternalSender.clone_eq y)]; simp

theorem Extensions.clone_eq {T : Type _} (inst : core.clone.Clone T) (x : extensions.Extensions T) :
    extensions.Extensions.Insts.CoreCloneClone.clone inst x = ok x := by
  unfold extensions.Extensions.Insts.CoreCloneClone.clone
  rw [vec_clone_id _ _ (fun y _ => Extension.clone_eq y)]
  simp [core.marker.PhantomData.Insts.CoreCloneClone.clone]

theorem Sender.clone_eq (x : framing.sender.Sender) :
    framing.sender.Sender.Insts.CoreCloneClone.clone x = ok x := by
  unfold framing.sender.Sender.Insts.CoreCloneClone.clone
  cases x <;> simp [binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCloneClone.clone,
    extensions.external_sender_extension.SenderExtensionIndex.Insts.CoreCloneClone.clone]

@[spec] theorem ciphersuite.signature.SignaturePublicKey.Insts.CoreCloneClone.clone.pf
  (self : ciphersuite.signature.SignaturePublicKey) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.signature.SignaturePublicKey.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq SignaturePublicKey.clone_eq _

@[spec] theorem credentials.Credential.Insts.CoreCloneClone.clone.pf
  (self : credentials.Credential) :
  ⦃ ⌜ True ⌝ ⦄
  credentials.Credential.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq Credential.clone_eq _

@[spec] theorem extensions.external_sender_extension.ExternalSender.Insts.CoreCloneClone.clone.pf
  (self : extensions.external_sender_extension.ExternalSender) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.external_sender_extension.ExternalSender.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq ExternalSender.clone_eq _

@[spec] theorem extensions.application_id_extension.ApplicationIdExtension.Insts.CoreCloneClone.clone.pf
  (self : extensions.application_id_extension.ApplicationIdExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.application_id_extension.ApplicationIdExtension.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq ApplicationIdExtension.clone_eq _

@[spec] theorem extensions.external_pub_extension.ExternalPubExtension.Insts.CoreCloneClone.clone.pf
  (self : extensions.external_pub_extension.ExternalPubExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.external_pub_extension.ExternalPubExtension.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq ExternalPubExtension.clone_eq _

@[spec] theorem extensions.ratchet_tree_extension.RatchetTreeExtension.Insts.CoreCloneClone.clone.pf
  (self : extensions.ratchet_tree_extension.RatchetTreeExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.ratchet_tree_extension.RatchetTreeExtension.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq RatchetTreeExtension.clone_eq _

@[spec] theorem treesync.node.encryption_keys.EncryptionKey.Insts.CoreCloneClone.clone.pf
  (self : treesync.node.encryption_keys.EncryptionKey) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.encryption_keys.EncryptionKey.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq EncryptionKey.clone_eq _

@[spec] theorem extensions.required_capabilities.RequiredCapabilitiesExtension.Insts.CoreCloneClone.clone.pf
  (self : extensions.required_capabilities.RequiredCapabilitiesExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.required_capabilities.RequiredCapabilitiesExtension.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq RequiredCapabilitiesExtension.clone_eq _

@[spec] theorem extensions.Extension.Insts.CoreCloneClone.clone.pf
  (self : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extension.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq Extension.clone_eq _

@[spec] theorem framing.sender.Sender.Insts.CoreCloneClone.clone.pf
  (self : framing.sender.Sender) :
  ⦃ ⌜ True ⌝ ⦄
  framing.sender.Sender.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq Sender.clone_eq _

@[spec] theorem extensions.UnknownExtension.Insts.CoreCloneClone.clone.pf
  (self : extensions.UnknownExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.UnknownExtension.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq UnknownExtension.clone_eq _

@[spec] theorem extensions.Extensions.Insts.CoreCloneClone.clone.pf
  {T : Type _}
  (corecloneCloneInst : core.clone.Clone T)
  (self : extensions.Extensions T) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extensions.Insts.CoreCloneClone.clone corecloneCloneInst self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  pf_of_eq Extensions.clone_eq _ _

end openmls
