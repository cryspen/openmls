/- LeafNode.check_extension_support, validate_locally. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.DataClone
import OpenmlsFull.Verification.PanicFreedom.DataSimple
import OpenmlsFull.Verification.PanicFreedom.DataExt
import OpenmlsFull.Verification.PanicFreedom.DataClosures
import OpenmlsFull.Verification.PanicFreedom.DataContains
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

@[spec] theorem treesync.node.leaf_node.LeafNode.check_extension_support.pf
  (self : treesync.node.leaf_node.LeafNode)
  (extensions1 : Slice extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.check_extension_support self extensions1
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNode.check_extension_support
  hax_mvcgen
  all_goals first
    | (subst_vars; refine ⟨rfl, ?_⟩
       exact yields_filter_slice _ () _ (ces_closure_total ()))
    | (refine ⟨ExtensionType.eqTotal, ?_⟩; exact yields_copied_slice _ _)
    | (obtain ⟨l, hy, -⟩ := ‹∃ l, _›; exact ⟨l, hy, fun x _ => ces_closure1_total _ x⟩)
    | (simp_all [log.Level.rank, log.LevelFilter.rank])

@[spec] theorem treesync.node.leaf_node.LeafNodePayload.validate_locally.pf
  (self : treesync.node.leaf_node.LeafNodePayload) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNodePayload.validate_locally self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNodePayload.validate_locally
  hax_mvcgen
  all_goals first
    | (subst_vars; exact yields_filter_slice_len _ () _ (vl_closure_total ()))
    | (simp_all [log.Level.rank, log.LevelFilter.rank])

@[spec] theorem treesync.node.leaf_node.LeafNode.validate_locally.pf
  (self : treesync.node.leaf_node.LeafNode) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.validate_locally self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNode.validate_locally; hax_mvcgen

end openmls
