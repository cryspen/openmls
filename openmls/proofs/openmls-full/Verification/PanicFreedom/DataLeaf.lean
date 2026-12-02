/- Lifetime, LeafNode accessors. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.DataClone
import OpenmlsFull.Verification.PanicFreedom.DataSimple
import OpenmlsFull.Verification.PanicFreedom.DataExt
import OpenmlsFull.Verification.PanicFreedom.DataCaps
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

@[spec] theorem key_packages.lifetime.Lifetime.validate_with_time.closure.Insts.CoreOpsFunctionFnOnceTupleSystemTimeErrorLifetimeError.call_once.pf
  (c : key_packages.lifetime.Lifetime.validate_with_time.closure)
  (tupled_args : std.time.SystemTimeError) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.lifetime.Lifetime.validate_with_time.closure.Insts.CoreOpsFunctionFnOnceTupleSystemTimeErrorLifetimeError.call_once c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold key_packages.lifetime.Lifetime.validate_with_time.closure.Insts.CoreOpsFunctionFnOnceTupleSystemTimeErrorLifetimeError.call_once; hax_mvcgen

@[spec] theorem key_packages.lifetime.Lifetime.validate_at.pf
  (self : key_packages.lifetime.Lifetime)
  (now : Std.U64) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.lifetime.Lifetime.validate_at self now
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold key_packages.lifetime.Lifetime.validate_at; hax_mvcgen

@[spec] theorem key_packages.lifetime.Lifetime.validate_with_time.pf
  (self : key_packages.lifetime.Lifetime)
  (now : std.time.SystemTime) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.lifetime.Lifetime.validate_with_time self now
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hd := systemTime_duration_since_spec now ⟨0⟩
  obtain ⟨r, hr, hq⟩ := Aeneas.Std.triple_iff_exists_ok.1 hd
  unfold key_packages.lifetime.Lifetime.validate_with_time
  have hu : std.time.UNIX_EPOCH = ok ⟨0⟩ := rfl
  rw [hu]; simp only [bind_ok]
  rw [hr]; simp only [bind_ok]
  rcases hq with ⟨-, d, rfl, -⟩ | ⟨-, e, rfl⟩
  · simp [core.result.Result.map_err, result_branch_ok]
    hax_mvcgen
  · simp [core.result.Result.map_err, result_branch_err, result_from_residual_blanket,
      key_packages.lifetime.Lifetime.validate_with_time.closure.Insts.CoreOpsFunctionFnOnceTupleSystemTimeErrorLifetimeError.call_once,
      key_packages.lifetime.Lifetime.validate_with_time.closure.Insts.CoreOpsFunctionFnOnceTupleSystemTimeErrorLifetimeError]
    exact triple_of_ok_exists ⟨_, rfl, trivial⟩

@[spec] theorem key_packages.lifetime.Lifetime.validate.pf
  (self : key_packages.lifetime.Lifetime) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.lifetime.Lifetime.validate self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold key_packages.lifetime.Lifetime.validate; hax_mvcgen

@[spec] theorem key_packages.lifetime.Lifetime.validate_with_policy.pf
  (self : key_packages.lifetime.Lifetime)
  (policy : group.mls_group.creation.LeafNodeLifetimePolicy) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.lifetime.Lifetime.validate_with_policy self policy
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold key_packages.lifetime.Lifetime.validate_with_policy
  cases policy <;> hax_mvcgen

@[spec] theorem treesync.node.leaf_node.LeafNode.life_time.pf
  (self : treesync.node.leaf_node.LeafNode) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.life_time self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNode.life_time
  hax_mvcgen

@[spec] theorem treesync.node.leaf_node.LeafNode.supports_extension.pf
  (self : treesync.node.leaf_node.LeafNode)
  (extension_type : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.supports_extension self extension_type
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNode.supports_extension
  hax_mvcgen
  exact ExtensionType.eq_total _ _

end openmls
