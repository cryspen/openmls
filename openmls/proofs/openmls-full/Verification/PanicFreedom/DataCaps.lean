/- Capabilities. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.DataClone
import OpenmlsFull.Verification.PanicFreedom.DataSimple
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

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.impl.ciphersuites.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.impl.ciphersuites self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.impl.ciphersuites; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.impl.credentials.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.impl.credentials self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.impl.credentials; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.impl.extensions.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.impl.extensions self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.impl.extensions; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.impl.proposals.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.impl.proposals self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.impl.proposals; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.impl.versions.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.impl.versions self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.impl.versions; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_ciphersuite.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities)
  (ciphersuite1 : openmls_traits.types.VerifiableCiphersuite) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_ciphersuite self ciphersuite1
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_ciphersuite; hax_mvcgen
  all_goals first | exact ⟨_, rfl⟩ | exact CredentialType.eq_total _ _ | exact ProtocolVersion.eq_total _ _

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_credential.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities)
  (credential_type : credentials.CredentialType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_credential self credential_type
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_credential; hax_mvcgen
  all_goals first | exact ⟨_, rfl⟩ | exact CredentialType.eq_total _ _ | exact ProtocolVersion.eq_total _ _

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_version.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities)
  (version : versions.ProtocolVersion) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_version self version
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_version; hax_mvcgen
  all_goals first | exact ⟨_, rfl⟩ | exact CredentialType.eq_total _ _ | exact ProtocolVersion.eq_total _ _

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut.pf
  (c : treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure)
  (tupled_args : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut; hax_mvcgen
  exact ⟨blanket_borrow_total _, ExtensionType.eqTotal⟩

end openmls
