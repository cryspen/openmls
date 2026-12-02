/- Extensions (find_by_type, iter, required_capabilities). -/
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

theorem find_by_type_loop_total (et : extensions.ExtensionType) :
    ∀ (l : List extensions.Extension) (it : core.slice.iter.Iter extensions.Extension),
      (it : Slice extensions.Extension).val = l →
      ∃ r, extensions.Extensions.find_by_type_loop it et = ok r := by
  intro l
  induction l with
  | nil =>
    intro it hs
    refine ⟨none, ?_⟩
    unfold extensions.Extensions.find_by_type_loop
    rw [loop.eq_1]
    simp [extensions.Extensions.find_by_type_loop.body, slice_iter_next_nil it hs]
  | cons x xs ih =>
    intro it hs
    obtain ⟨it', hn, hs'⟩ := slice_iter_next_cons it x xs hs
    obtain ⟨r, hr⟩ := ih it' hs'
    obtain ⟨t, ht⟩ := ok_of_pf (extensions.Extension.extension_type.pf x)
    obtain ⟨b, hb⟩ := ExtensionType.eq_total t et
    cases b
    · have hbody : extensions.Extensions.find_by_type_loop.body et it = ok (cont it') := by
        simp [extensions.Extensions.find_by_type_loop.body, hn, ht, hb]
      refine ⟨r, ?_⟩
      unfold extensions.Extensions.find_by_type_loop at hr ⊢
      rw [loop.eq_1]
      simp only [hbody, bind_ok]
      exact hr
    · have hbody : extensions.Extensions.find_by_type_loop.body et it = ok (done (some x)) := by
        simp [extensions.Extensions.find_by_type_loop.body, hn, ht, hb]
      refine ⟨some x, ?_⟩
      unfold extensions.Extensions.find_by_type_loop
      rw [loop.eq_1]
      simp only [hbody, bind_ok]

@[spec] theorem extensions.Extensions.find_by_type_loop.body.pf
  (extension_type : extensions.ExtensionType)
  (iter : core.slice.iter.Iter extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extensions.find_by_type_loop.body extension_type iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.Extensions.find_by_type_loop.body
  hax_mvcgen

@[spec] theorem extensions.Extensions.find_by_type_loop.pf
  (iter : core.slice.iter.Iter extensions.Extension)
  (extension_type : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extensions.find_by_type_loop iter extension_type
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := find_by_type_loop_total extension_type _ iter rfl
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, hr, trivial⟩

@[spec] theorem extensions.Extensions.find_by_type.pf
  {T : Type _}
  (self : extensions.Extensions T)
  (extension_type : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extensions.find_by_type self extension_type
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.Extensions.find_by_type; hax_mvcgen

@[spec] theorem extensions.Extensions.iter.pf
  {T : Type _}
  {Clause0_Error : Type _}
  (ExtensionValidatorInst : extensions.ExtensionValidator T Clause0_Error)
  (self : extensions.Extensions T) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extensions.iter ExtensionValidatorInst self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.Extensions.iter; hax_mvcgen

@[spec] theorem extensions.Extensions.iter.spec_val {T : Type _} {Clause0_Error : Type _}
    (inst : extensions.ExtensionValidator T Clause0_Error) (self : extensions.Extensions T) :
    ⦃ ⌜ True ⌝ ⦄ extensions.Extensions.iter inst self
    ⦃ ⇓ r => ⌜ (r : Slice extensions.Extension).val = (self.unique : Slice extensions.Extension).val ⌝ ⦄ := by
  unfold extensions.Extensions.iter
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice, bind_ok]
  exact triple_of_ok_exists ⟨_, rfl, rfl⟩

@[spec] theorem extensions.Extensions.required_capabilities.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionOptionShared1RequiredCapabilitiesExtension.call_once.pf
  {T : Type _}
  (c : extensions.Extensions.required_capabilities.closure T)
  (tupled_args : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extensions.required_capabilities.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionOptionShared1RequiredCapabilitiesExtension.call_once c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.Extensions.required_capabilities.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionOptionShared1RequiredCapabilitiesExtension.call_once
  cases tupled_args <;> hax_mvcgen

@[spec] theorem extensions.Extensions.required_capabilities.pf
  {T : Type _}
  (self : extensions.Extensions T) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extensions.required_capabilities self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.Extensions.required_capabilities
  hax_mvcgen

end openmls
