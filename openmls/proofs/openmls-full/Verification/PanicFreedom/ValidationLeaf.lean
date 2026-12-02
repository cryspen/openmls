/- panic freedom of the leaf-node checks of `group/public_group/validation.rs`
(`validate_leaf_node_capabilities`, `validate_leaf_node`,
`validate_key_package_for_add_with_lifetime_policy`, `check_extension_support`). -/
import OpenmlsFull.Verification.PanicFreedom.ValidationClosures
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000
namespace openmls
@[spec] theorem group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.pf
  (self : group.public_group.PublicGroup)
  (leaf_node : treesync.node.leaf_node.LeafNode) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_leaf_node_capabilities self leaf_node
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_leaf_node_capabilities
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_leaf_node.pf
  (self : group.public_group.PublicGroup)
  (leaf_node : treesync.node.leaf_node.LeafNode)
  (lifetime_policy : group.mls_group.creation.LeafNodeLifetimePolicy) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_leaf_node self leaf_node lifetime_policy
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_leaf_node
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.pf
  (self : group.public_group.PublicGroup)
  (key_package : key_packages.KeyPackage)
  (lifetime_policy : group.mls_group.creation.LeafNodeLifetimePolicy) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy self key_package lifetime_policy
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

end openmls
