/- Capabilities.contains_extensions. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.DataClone
import OpenmlsFull.Verification.PanicFreedom.DataSimple
import OpenmlsFull.Verification.PanicFreedom.DataExt
import OpenmlsFull.Verification.PanicFreedom.DataClosures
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

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.pf
  {T0 : Type _}
  {Clause0_Error : Type _}
  (extensionsExtensionValidatorInst : extensions.ExtensionValidator T0 Clause0_Error)
  (self : treesync.node.leaf_node.capabilities.Capabilities)
  (extensions1 : extensions.Extensions T0) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_extensions extensionsExtensionValidatorInst self extensions1
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_extensions
  hax_mvcgen
  all_goals first
    | (subst_vars; refine ⟨rfl, ?_⟩
       exact yields_filter_map_slice _ () _ () _ (ce_closure_total extensionsExtensionValidatorInst ()) (ce_closure1_total extensionsExtensionValidatorInst ()))
    | (refine ⟨ExtensionType.eqTotal, ?_⟩; exact yields_copied_slice _ _)
    | (obtain ⟨l, hy, -⟩ := ‹∃ l, _›; exact ⟨l, hy, fun x _ => ce_closure2_total extensionsExtensionValidatorInst _ x⟩)

end openmls
