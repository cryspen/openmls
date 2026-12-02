/- small total functions: conversions, equality, accessors. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.DataClone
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

/-- `.pf` of a function as an existence statement. -/
@[spec] theorem U16.Insts.CoreConvertFromCredentialType.from.pf
  (value : credentials.CredentialType) :
  ⦃ ⌜ True ⌝ ⦄
  U16.Insts.CoreConvertFromCredentialType.from value
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold U16.Insts.CoreConvertFromCredentialType.from; hax_mvcgen

@[spec] theorem U16.Insts.CoreConvertFromExtensionType.from.pf
  (value : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  U16.Insts.CoreConvertFromExtensionType.from value
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold U16.Insts.CoreConvertFromExtensionType.from; hax_mvcgen

@[spec] theorem credentials.CredentialType.Insts.CoreConvertFromU16.from.pf
  (value : Std.U16) :
  ⦃ ⌜ True ⌝ ⦄
  credentials.CredentialType.Insts.CoreConvertFromU16.from value
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold credentials.CredentialType.Insts.CoreConvertFromU16.from; hax_mvcgen

@[spec] theorem extensions.ExtensionType.Insts.CoreConvertFromU16.from.pf
  (a : Std.U16) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.ExtensionType.Insts.CoreConvertFromU16.from a
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.ExtensionType.Insts.CoreConvertFromU16.from; hax_mvcgen

@[spec] theorem extensions.ExtensionType.is_default.pf
  (self : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.ExtensionType.is_default self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.ExtensionType.is_default; hax_mvcgen

@[spec] theorem extensions.ExtensionType.is_valid_in_group_context.pf
  (self : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.ExtensionType.is_valid_in_group_context self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.ExtensionType.is_valid_in_group_context; hax_mvcgen

@[spec] theorem extensions.ExtensionType.is_valid_in_leaf_node.pf
  (self : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.ExtensionType.is_valid_in_leaf_node self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.ExtensionType.is_valid_in_leaf_node; hax_mvcgen

@[spec] theorem extensions.Extension.extension_type.pf
  (self : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extension.extension_type self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.Extension.extension_type; hax_mvcgen

@[spec] theorem credentials.CredentialType.Insts.CoreCmpPartialEqCredentialType.eq.pf
  (self : credentials.CredentialType)
  (other : credentials.CredentialType) :
  ⦃ ⌜ True ⌝ ⦄
  credentials.CredentialType.Insts.CoreCmpPartialEqCredentialType.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold credentials.CredentialType.Insts.CoreCmpPartialEqCredentialType.eq; hax_mvcgen

@[spec] theorem extensions.ExtensionType.Insts.CoreCmpPartialEqExtensionType.eq.pf
  (self : extensions.ExtensionType)
  (other : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.ExtensionType.Insts.CoreCmpPartialEqExtensionType.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.ExtensionType.Insts.CoreCmpPartialEqExtensionType.eq; hax_mvcgen

theorem ExtensionType.eq_total : ∀ a b, ∃ r, extensions.ExtensionType.Insts.CoreCmpPartialEqExtensionType.eq a b = ok r :=
  fun a b => ok_of_pf (extensions.ExtensionType.Insts.CoreCmpPartialEqExtensionType.eq.pf a b)

theorem CredentialType.eq_total : ∀ a b, ∃ r, credentials.CredentialType.Insts.CoreCmpPartialEqCredentialType.eq a b = ok r :=
  fun a b => ok_of_pf (credentials.CredentialType.Insts.CoreCmpPartialEqCredentialType.eq.pf a b)

theorem ExtensionType.eqTotal : EqTotal extensions.ExtensionType.Insts.CoreCmpEq := ExtensionType.eq_total
theorem CredentialType.eqTotal : EqTotal credentials.CredentialType.Insts.CoreCmpEq := CredentialType.eq_total

@[spec] theorem framing.sender.Sender.as_member.pf
  (self : framing.sender.Sender) :
  ⦃ ⌜ True ⌝ ⦄
  framing.sender.Sender.as_member self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold framing.sender.Sender.as_member; hax_mvcgen

@[spec] theorem framing.sender.Sender.Insts.CoreCmpPartialEqSender.eq.pf
  (self : framing.sender.Sender)
  (other : framing.sender.Sender) :
  ⦃ ⌜ True ⌝ ⦄
  framing.sender.Sender.Insts.CoreCmpPartialEqSender.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold framing.sender.Sender.Insts.CoreCmpPartialEqSender.eq; hax_mvcgen

@[spec] theorem P.Insts.CoreOpsFunctionFnOnceTupleCryptoErrorLibraryError.call_once.pf
  (state : openmls_traits.types.CryptoError → RustM error.LibraryError)
  (args : openmls_traits.types.CryptoError) :
  ⦃ ⌜ True ⌝ ⦄
  P.Insts.CoreOpsFunctionFnOnceTupleCryptoErrorLibraryError.call_once state args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold P.Insts.CoreOpsFunctionFnOnceTupleCryptoErrorLibraryError.call_once; hax_mvcgen

@[spec] theorem P.Insts.CoreOpsFunctionFnOnceTupleErrorLibraryError.call_once.pf
  (state : tls_codec.Error → RustM error.LibraryError)
  (args : tls_codec.Error) :
  ⦃ ⌜ True ⌝ ⦄
  P.Insts.CoreOpsFunctionFnOnceTupleErrorLibraryError.call_once state args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold P.Insts.CoreOpsFunctionFnOnceTupleErrorLibraryError.call_once; hax_mvcgen

@[spec] theorem error.LibraryError.custom.pf
  (s : Str) :
  ⦃ ⌜ True ⌝ ⦄
  error.LibraryError.custom s
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold error.LibraryError.custom; hax_mvcgen

@[spec] theorem extensions.codec.vlbytes_len_len.pf
  (length : Std.Usize) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.codec.vlbytes_len_len length
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.codec.vlbytes_len_len; hax_mvcgen

@[spec] theorem group.group_context.GroupContext.Insts.OpenmlsExtensionsExtensionValidatorExtensionTypeNotValidInGroupContextError.validate_extension_type.pf
  (extension_type : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  group.group_context.GroupContext.Insts.OpenmlsExtensionsExtensionValidatorExtensionTypeNotValidInGroupContextError.validate_extension_type extension_type
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.group_context.GroupContext.Insts.OpenmlsExtensionsExtensionValidatorExtensionTypeNotValidInGroupContextError.validate_extension_type; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.LeafNode.Insts.OpenmlsExtensionsExtensionValidatorExtensionTypeNotValidInLeafNodeError.validate_extension_type.pf
  (extension_type : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.Insts.OpenmlsExtensionsExtensionValidatorExtensionTypeNotValidInLeafNodeError.validate_extension_type extension_type
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNode.Insts.OpenmlsExtensionsExtensionValidatorExtensionTypeNotValidInLeafNodeError.validate_extension_type; hax_mvcgen

@[spec] theorem versions.ProtocolVersion.Insts.CoreCmpOrd.cmp.pf
  (self : versions.ProtocolVersion)
  (other : versions.ProtocolVersion) :
  ⦃ ⌜ True ⌝ ⦄
  versions.ProtocolVersion.Insts.CoreCmpOrd.cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold versions.ProtocolVersion.Insts.CoreCmpOrd.cmp; hax_mvcgen

@[spec] theorem versions.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq.pf
  (self : versions.ProtocolVersion)
  (other : versions.ProtocolVersion) :
  ⦃ ⌜ True ⌝ ⦄
  versions.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold versions.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq; hax_mvcgen

@[spec] theorem versions.ProtocolVersion.Insts.CoreCmpPartialOrdProtocolVersion.partial_cmp.pf
  (self : versions.ProtocolVersion)
  (other : versions.ProtocolVersion) :
  ⦃ ⌜ True ⌝ ⦄
  versions.ProtocolVersion.Insts.CoreCmpPartialOrdProtocolVersion.partial_cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold versions.ProtocolVersion.Insts.CoreCmpPartialOrdProtocolVersion.partial_cmp; hax_mvcgen

@[spec] theorem skip_validation.checks.leaf_node_lifetime.FLAG.pf :
  ⦃ ⌜ True ⌝ ⦄
  skip_validation.checks.leaf_node_lifetime.FLAG
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold skip_validation.checks.leaf_node_lifetime.FLAG; hax_mvcgen

@[spec] theorem skip_validation.is_disabled.leaf_node_lifetime.pf :
  ⦃ ⌜ True ⌝ ⦄
  skip_validation.is_disabled.leaf_node_lifetime
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold skip_validation.is_disabled.leaf_node_lifetime; hax_mvcgen

@[spec] theorem extensions.required_capabilities.RequiredCapabilitiesExtension.impl.credential_types.pf
  (self : extensions.required_capabilities.RequiredCapabilitiesExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.required_capabilities.RequiredCapabilitiesExtension.impl.credential_types self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.required_capabilities.RequiredCapabilitiesExtension.impl.credential_types; hax_mvcgen

@[spec] theorem extensions.required_capabilities.RequiredCapabilitiesExtension.impl.extension_types.pf
  (self : extensions.required_capabilities.RequiredCapabilitiesExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.required_capabilities.RequiredCapabilitiesExtension.impl.extension_types self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.required_capabilities.RequiredCapabilitiesExtension.impl.extension_types; hax_mvcgen

@[spec] theorem extensions.required_capabilities.RequiredCapabilitiesExtension.impl.proposal_types.pf
  (self : extensions.required_capabilities.RequiredCapabilitiesExtension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.required_capabilities.RequiredCapabilitiesExtension.impl.proposal_types self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.required_capabilities.RequiredCapabilitiesExtension.impl.proposal_types; hax_mvcgen

@[spec] theorem extensions.required_capabilities.RequiredCapabilitiesExtension.new.pf
  (extension_types : Slice extensions.ExtensionType)
  (proposal_types : Slice messages.proposals.ProposalType)
  (credential_types : Slice credentials.CredentialType) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.required_capabilities.RequiredCapabilitiesExtension.new extension_types proposal_types credential_types
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.required_capabilities.RequiredCapabilitiesExtension.new; hax_mvcgen
  all_goals exact ⟨_, rfl⟩

@[spec] theorem extensions.required_capabilities.RequiredCapabilitiesExtension.requires_extension_type_support.pf
  (self : extensions.required_capabilities.RequiredCapabilitiesExtension)
  (ext_type : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.required_capabilities.RequiredCapabilitiesExtension.requires_extension_type_support self ext_type
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.required_capabilities.RequiredCapabilitiesExtension.requires_extension_type_support; hax_mvcgen
  exact ExtensionType.eq_total _ _

@[spec] theorem ciphersuite.signature.SignaturePublicKey.as_slice.pf
  (self : ciphersuite.signature.SignaturePublicKey) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.signature.SignaturePublicKey.as_slice self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ciphersuite.signature.SignaturePublicKey.as_slice; hax_mvcgen

@[spec] theorem key_packages.InitKey.as_slice.pf
  (self : key_packages.InitKey) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.InitKey.as_slice self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold key_packages.InitKey.as_slice; hax_mvcgen

@[spec] theorem treesync.node.encryption_keys.EncryptionKey.as_slice.pf
  (self : treesync.node.encryption_keys.EncryptionKey) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.encryption_keys.EncryptionKey.as_slice self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.encryption_keys.EncryptionKey.as_slice; hax_mvcgen

theorem ProtocolVersion.eq_total : ∀ a b, ∃ r, versions.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq a b = ok r :=
  fun a b => ok_of_pf (versions.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq.pf a b)

@[spec] theorem ciphersuite.signature.SignaturePublicKey.Insts.CoreCmpPartialEqSignaturePublicKey.eq.pf
  (self : ciphersuite.signature.SignaturePublicKey)
  (other : ciphersuite.signature.SignaturePublicKey) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.signature.SignaturePublicKey.Insts.CoreCmpPartialEqSignaturePublicKey.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ciphersuite.signature.SignaturePublicKey.Insts.CoreCmpPartialEqSignaturePublicKey.eq
  unfold tls_codec.quic_vec.VLBytes.Insts.CoreCmpPartialEqVLBytes.eq; hax_mvcgen

end openmls
