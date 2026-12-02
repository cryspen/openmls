/- Spec library: `Option` methods used by the proofs (CoreModels hax-lean v0.3.34).

`Option::is_some` and `ok_or` are in TlsCodec's `MissingCoreModelsSpecs`. Here: `map`, `and_then`,
`filter`, `ok_or_else` (closures run through `FnOnce::call_once`, as hypotheses on the postcondition
of the closure call: the pattern of `Result::map_spec`), and the closure-free `unwrap_or`,
`as_ref`, `is_none`, `Default`, `clone`.
`ok_or_spec` (not tagged upstream) is tagged here. -/
import OpenmlsFull.Assumptions.DepsModels
import OpenmlsFull.Verification.Std.Iter
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.deprecated.syntax false
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000
namespace openmls

attribute [spec] core.option.Option.ok_or_spec

@[spec] theorem core.option.Option.unwrap_or_spec {T : Type _} (o : core.option.Option T) (d : T) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.unwrap_or o d
    ⦃ ⇓ r => ⌜ r = match o with | some x => x | none => d ⌝ ⦄ := by
  unfold core.option.Option.unwrap_or; cases o <;> mvcgen

@[spec] theorem core.option.Option.as_ref_spec {T : Type _} (o : core.option.Option T) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.as_ref o ⦃ ⇓ r => ⌜ r = o ⌝ ⦄ := by
  unfold core.option.Option.as_ref; cases o <;> mvcgen

@[spec] theorem core.option.Option.is_none_spec {T : Type _} (o : core.option.Option T) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.is_none o ⦃ ⇓ r => ⌜ r = o.isNone ⌝ ⦄ := by
  unfold core.option.Option.is_none core.option.Option.is_some; cases o <;> mvcgen

@[spec] theorem core.option.Option.Insts.CoreDefaultDefault.default_spec (T : Type _) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.Insts.CoreDefaultDefault.default T ⦃ ⇓ r => ⌜ r = none ⌝ ⦄ := by
  unfold core.option.Option.Insts.CoreDefaultDefault.default; mvcgen

@[spec] theorem core.option.Option.map_spec {T U F : Type _}
    (FnInst : core.ops.function.FnOnce F T U) (o : core.option.Option T) (f : F)
    {Q : PostCond (core.option.Option U) RustM.postShape}
    (hsome : ∀ x, o = some x →
      ⦃ ⌜ True ⌝ ⦄ FnInst.call_once f x ⦃ ⇓ y => ⌜ Aeneas.Std.PostCond.ok Q (some y) ⌝ ⦄)
    (hnone : o = none → Aeneas.Std.PostCond.ok Q none) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.map FnInst o f ⦃ Q ⦄ := by
  unfold core.option.Option.map
  cases o with
  | none => have h := hnone rfl; mvcgen
  | some x => have h := hsome x rfl; mvcgen [h]

@[spec] theorem core.option.Option.and_then_spec {T U F : Type _}
    (FnInst : core.ops.function.FnOnce F T (core.option.Option U)) (o : core.option.Option T) (f : F)
    {Q : PostCond (core.option.Option U) RustM.postShape}
    (hsome : ∀ x, o = some x → ⦃ ⌜ True ⌝ ⦄ FnInst.call_once f x ⦃ Q ⦄)
    (hnone : o = none → Aeneas.Std.PostCond.ok Q none) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.and_then FnInst o f ⦃ Q ⦄ := by
  unfold core.option.Option.and_then
  cases o with
  | none => have h := hnone rfl; mvcgen
  | some x => have h := hsome x rfl; mvcgen [h]

@[spec] theorem core.option.Option.filter_spec {T P : Type _}
    (FnInst : core.ops.function.FnOnce P T Bool) (o : core.option.Option T) (p : P)
    {Q : PostCond (core.option.Option T) RustM.postShape}
    (hsome : ∀ x, o = some x →
      ⦃ ⌜ True ⌝ ⦄ FnInst.call_once p x
      ⦃ ⇓ b => ⌜ Aeneas.Std.PostCond.ok Q (if b then some x else none) ⌝ ⦄)
    (hnone : o = none → Aeneas.Std.PostCond.ok Q none) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.filter FnInst o p ⦃ Q ⦄ := by
  unfold core.option.Option.filter
  cases o with
  | none => have h := hnone rfl; mvcgen
  | some x =>
    have h := hsome x rfl
    mvcgen [h]
    all_goals simp_all

@[spec] theorem core.option.Option.ok_or_else_spec {T E F : Type _}
    (FnInst : core.ops.function.FnOnce F Unit E) (o : core.option.Option T) (f : F)
    {Q : PostCond (core.result.Result T E) RustM.postShape}
    (hsome : ∀ x, o = some x → Aeneas.Std.PostCond.ok Q (.Ok x))
    (hnone : o = none →
      ⦃ ⌜ True ⌝ ⦄ FnInst.call_once f () ⦃ ⇓ e => ⌜ Aeneas.Std.PostCond.ok Q (.Err e) ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.ok_or_else FnInst o f ⦃ Q ⦄ := by
  unfold core.option.Option.ok_or_else
  cases o with
  | none => have h := hnone rfl; mvcgen [h]
  | some x => have h := hsome x rfl; mvcgen

@[spec] theorem core.option.Option.Insts.CoreCloneClone.clone_spec {T : Type _}
    (CloneInst : core.clone.Clone T) (o : core.option.Option T)
    {Q : PostCond (core.option.Option T) RustM.postShape}
    (hsome : ∀ x, o = some x →
      ⦃ ⌜ True ⌝ ⦄ CloneInst.clone x ⦃ ⇓ y => ⌜ Aeneas.Std.PostCond.ok Q (some y) ⌝ ⦄)
    (hnone : o = none → Aeneas.Std.PostCond.ok Q none) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.Insts.CoreCloneClone.clone CloneInst o ⦃ Q ⦄ := by
  unfold core.option.Option.Insts.CoreCloneClone.clone
  cases o with
  | none => have h := hnone rfl; mvcgen
  | some x => have h := hsome x rfl; mvcgen [h]

/-- `option.into_iter()`: the iterator holds the item, and yields it. -/
theorem option_into_iter_yields {T : Type _} (o : Option T) :
    ∃ it, core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter o = ok it ∧
      Yields (core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator T) it o.toList :=
  ⟨⟨o⟩, rfl, yields_option_into_iter o⟩

end openmls
