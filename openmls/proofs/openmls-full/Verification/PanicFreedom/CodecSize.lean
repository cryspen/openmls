/- Codec: `tls_serialized_len` panic freedom (SIZE functions called outside serialization).
Part 1: types without extensions (derived impls: `len_add` saturates, one tactic call each). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.Std.TlsCodec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.deprecated.syntax false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace openmls

attribute [spec] tls_codec.quic_vec.VLBytes.Insts.Tls_codecSize.tls_serialized_len_spec.panic_freedom
  tls_codec.quic_vec.VLByteSlice.Insts.Tls_codecSize.tls_serialized_len_spec.panic_freedom
  tls_codec.U32.Insts.Tls_codecSize.tls_serialized_len_spec.panic_freedom
  tls_codec.U64.Insts.Tls_codecSize.tls_serialized_len_spec.panic_freedom

/-- `Vec<T>::tls_serialized_len` when the element size is total on every value. -/
theorem vec_size_of {T : Type _} (inst : tls_codec.Size T)
    (hs : ∀ x, ⦃ ⌜ True ⌝ ⦄ inst.tls_serialized_len x ⦃ ⇓ _ => ⌜ True ⌝ ⦄) (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄ tls_codec.alloc.vec.Vec.Insts.Tls_codecSize.tls_serialized_len inst v
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  alloc.vec.Vec.size_pf_on inst v (fun x _ => hs x)

theorem VerifiableCiphersuite_size_pf (x : openmls_traits.types.VerifiableCiphersuite) :
    ⦃ ⌜ True ⌝ ⦄ openmls_traits.types.VerifiableCiphersuite.Insts.Tls_codecSize.tls_serialized_len x
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold openmls_traits.types.VerifiableCiphersuite.Insts.Tls_codecSize.tls_serialized_len
  hax_mvcgen

@[spec] theorem ciphersuite.signature.Signature.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : ciphersuite.signature.Signature) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.signature.Signature.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ciphersuite.signature.Signature.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0Signature.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : ciphersuite.signature.Signature) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0Signature.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0Signature.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem ciphersuite.signature.SignaturePublicKey.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : ciphersuite.signature.SignaturePublicKey) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.signature.SignaturePublicKey.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ciphersuite.signature.SignaturePublicKey.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0SignaturePublicKey.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : ciphersuite.signature.SignaturePublicKey) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0SignaturePublicKey.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0SignaturePublicKey.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem group.GroupId.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : group.GroupId) :
  ⦃ ⌜ True ⌝ ⦄
  group.GroupId.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.GroupId.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0GroupId.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : group.GroupId) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0GroupId.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0GroupId.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem key_packages.InitKey.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : key_packages.InitKey) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.InitKey.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold key_packages.InitKey.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0InitKey.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : key_packages.InitKey) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0InitKey.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0InitKey.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem treesync.node.encryption_keys.EncryptionKey.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : treesync.node.encryption_keys.EncryptionKey) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.encryption_keys.EncryptionKey.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.encryption_keys.EncryptionKey.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0EncryptionKey.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : treesync.node.encryption_keys.EncryptionKey) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0EncryptionKey.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0EncryptionKey.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem extensions.application_id_extension.ApplicationIdExtension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.application_id_extension.ApplicationIdExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.application_id_extension.ApplicationIdExtension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.application_id_extension.ApplicationIdExtension.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0ApplicationIdExtension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.application_id_extension.ApplicationIdExtension) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0ApplicationIdExtension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0ApplicationIdExtension.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem extensions.external_pub_extension.ExternalPubExtension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.external_pub_extension.ExternalPubExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.external_pub_extension.ExternalPubExtension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.external_pub_extension.ExternalPubExtension.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0ExternalPubExtension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.external_pub_extension.ExternalPubExtension) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0ExternalPubExtension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0ExternalPubExtension.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem extensions.ratchet_tree_extension.RatchetTreeExtension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.ratchet_tree_extension.RatchetTreeExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.ratchet_tree_extension.RatchetTreeExtension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.ratchet_tree_extension.RatchetTreeExtension.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0RatchetTreeExtension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.ratchet_tree_extension.RatchetTreeExtension) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0RatchetTreeExtension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0RatchetTreeExtension.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem credentials.Credential.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : credentials.Credential) :
  ⦃ ⌜ True ⌝ ⦄
  credentials.Credential.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold credentials.Credential.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0Credential.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : credentials.Credential) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0Credential.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0Credential.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem key_packages.lifetime.Lifetime.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : key_packages.lifetime.Lifetime) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.lifetime.Lifetime.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold key_packages.lifetime.Lifetime.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0Lifetime.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : key_packages.lifetime.Lifetime) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0Lifetime.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0Lifetime.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.LeafNodeSource.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : treesync.node.leaf_node.LeafNodeSource) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNodeSource.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNodeSource.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hpv := vec_size_of (versions.ProtocolVersion.Insts.Tls_codecSize) (fun x => pf_true_of_triple (versions.ProtocolVersion.Insts.Tls_codecSize.tls_serialized_len.pf_trivial x))
  have hvc := vec_size_of (openmls_traits.types.VerifiableCiphersuite.Insts.Tls_codecSize) VerifiableCiphersuite_size_pf
  have het := vec_size_of (extensions.ExtensionType.Insts.Tls_codecSize) (fun x => pf_true_of_triple (extensions.ExtensionType.Insts.Tls_codecSize.tls_serialized_len.pf_trivial x))
  have hpt := vec_size_of (messages.proposals.ProposalType.Insts.Tls_codecSize) (fun x => pf_true_of_triple (messages.proposals.ProposalType.Insts.Tls_codecSize.tls_serialized_len.pf_trivial x))
  have hct := vec_size_of (credentials.CredentialType.Insts.Tls_codecSize) (fun x => pf_true_of_triple (credentials.CredentialType.Insts.Tls_codecSize.tls_serialized_len.pf_trivial x))
  unfold treesync.node.leaf_node.capabilities.Capabilities.Insts.Tls_codecSize.tls_serialized_len
  mvcgen [hpv, hvc, het, hpt, hct]

@[spec] theorem Shared0Capabilities.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0Capabilities.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0Capabilities.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem extensions.required_capabilities.RequiredCapabilitiesExtension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.required_capabilities.RequiredCapabilitiesExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.required_capabilities.RequiredCapabilitiesExtension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have het := vec_size_of (extensions.ExtensionType.Insts.Tls_codecSize) (fun x => pf_true_of_triple (extensions.ExtensionType.Insts.Tls_codecSize.tls_serialized_len.pf_trivial x))
  have hpt := vec_size_of (messages.proposals.ProposalType.Insts.Tls_codecSize) (fun x => pf_true_of_triple (messages.proposals.ProposalType.Insts.Tls_codecSize.tls_serialized_len.pf_trivial x))
  have hct := vec_size_of (credentials.CredentialType.Insts.Tls_codecSize) (fun x => pf_true_of_triple (credentials.CredentialType.Insts.Tls_codecSize.tls_serialized_len.pf_trivial x))
  unfold extensions.required_capabilities.RequiredCapabilitiesExtension.Insts.Tls_codecSize.tls_serialized_len
  mvcgen [het, hpt, hct]

@[spec] theorem Shared0RequiredCapabilitiesExtension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.required_capabilities.RequiredCapabilitiesExtension) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0RequiredCapabilitiesExtension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0RequiredCapabilitiesExtension.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem extensions.external_sender_extension.ExternalSender.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.external_sender_extension.ExternalSender) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.external_sender_extension.ExternalSender.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.external_sender_extension.ExternalSender.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0ExternalSender.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.external_sender_extension.ExternalSender) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0ExternalSender.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0ExternalSender.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

end openmls
