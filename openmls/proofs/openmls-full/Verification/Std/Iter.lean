/- Iterator specification framework for the openmls-full proofs (CoreModels hax-lean v0.3.34).

`Yields inst it l`: the iterator `it` yields exactly the list `l` by successive calls of
`inst.next`, then stops. (DEFINITION, not an assumption. `next` is a function, so `l` is unique:
`Yields.unique`.) Everything else is a composition lemma:
- sources: slice `Iter`, `Vec::into_iter`, `Option::into_iter`;
- adapters: `Map, Filter, FilterMap, Enumerate, Chain, Zip`: `Yields` of the adapter state built
  by the `.default` constructor, from `Yields` of the underlying iterator and a closure that is
  pure on the yielded items (`call_mut f x = ok (g x, f)`);
- consumers: `all, any, count, find, find_map, position, fold, collect` into `Vec`
  and `Result<Vec, _>`, as equations `… = ok r` (hence panic freedom) and, where the
  closures are only known to be total, in the relational "_total" form.

Nothing here is assumed. Names are prefixed `openmls.` (lemmas `yields_*`, `iter_*`, `collect_*`).
Cloned / Copied are modelled elsewhere (`Std/Collections.lean`); finiteness predicates and the
consumer specs stated with them in `Std/Finite.lean`. -/
import Aeneas
import CoreModels
import TlsCodec.Assumptions.MissingCoreModelsSpecs
import OpenmlsFull.Assumptions.MissingStdModels
import OpenmlsFull.Verification.HaxLemmas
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

/-! ## `Yields` -/

/-- The iterator `it` yields exactly `l`, then is exhausted, by successive calls of `next`. -/
def Yields {I Item : Type _} (inst : core.iter.traits.iterator.Iterator I Item) (it : I) :
    List Item → Prop
  | [] => ∃ it', inst.next it = ok (none, it')
  | x :: xs => ∃ it', inst.next it = ok (some x, it') ∧ Yields inst it' xs

theorem Yields.unique {I Item : Type _} {inst : core.iter.traits.iterator.Iterator I Item}
    {it : I} {l l' : List Item} (h : Yields inst it l) (h' : Yields inst it l') : l = l' := by
  induction l generalizing it l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y ys =>
      obtain ⟨a, ha⟩ := h
      obtain ⟨b, hb, -⟩ := h'
      rw [ha] at hb
      simp at hb
  | cons x xs ih =>
    cases l' with
    | nil =>
      obtain ⟨a, ha, -⟩ := h
      obtain ⟨b, hb⟩ := h'
      rw [ha] at hb
      simp at hb
    | cons y ys =>
      obtain ⟨a, ha, hy⟩ := h
      obtain ⟨b, hb, hy'⟩ := h'
      rw [ha] at hb
      simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ih hy hy']

/-- One step of a finite iterator: it stops, or yields the head of the list and continues. -/
theorem Yields.next_cases {I Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item}
    {it : I} {l : List Item} (h : Yields iI it l) :
    (∃ it', iI.next it = ok (none, it')) ∨
      (∃ x it' xs, l = x :: xs ∧ iI.next it = ok (some x, it') ∧ Yields iI it' xs) := by
  cases l with
  | nil => exact Or.inl h
  | cons x xs => obtain ⟨it', h1, h2⟩ := h; exact Or.inr ⟨x, it', xs, rfl, h1, h2⟩

theorem yields_congr_next {I Item : Type _} (inst : core.iter.traits.iterator.Iterator I Item)
    (a b : I) (h : inst.next a = inst.next b) (l : List Item) : Yields inst a l ↔ Yields inst b l := by
  cases l <;> simp [Yields, h]

/-- A closure that is total on `l` and leaves its state unchanged returns `g x` on each `x ∈ l`
(the shape of the closures of the extraction: accessors and predicates). -/
def PureOn {F A B : Type _} (fI : core.ops.function.FnMut F A B) (f : F) (g : A → B) (l : List A) :
    Prop := ∀ x ∈ l, fI.call_mut f x = ok (g x, f)

/-- A closure that returns (no panic) on each `x ∈ l` and leaves its state unchanged. -/
def TotalOn {F A B : Type _} (fI : core.ops.function.FnMut F A B) (f : F) (l : List A) : Prop :=
  ∀ x ∈ l, ∃ y, fI.call_mut f x = ok (y, f)

theorem PureOn.totalOn {F A B : Type _} {fI : core.ops.function.FnMut F A B} {f : F} {g : A → B}
    {l : List A} (h : PureOn fI f g l) : TotalOn fI f l := fun x hx => ⟨g x, h x hx⟩

theorem PureOn.mono {F A B : Type _} {fI : core.ops.function.FnMut F A B} {f : F} {g : A → B}
    {l l' : List A} (h : PureOn fI f g l) (hl : ∀ x ∈ l', x ∈ l) : PureOn fI f g l' :=
  fun x hx => h x (hl x hx)

theorem PureOn.cons {F A B : Type _} {fI : core.ops.function.FnMut F A B} {f : F} {g : A → B}
    {x : A} {xs : List A} (h : PureOn fI f g (x :: xs)) :
    fI.call_mut f x = ok (g x, f) ∧ PureOn fI f g xs :=
  ⟨h x (by simp), fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem TotalOn.cons {F A B : Type _} {fI : core.ops.function.FnMut F A B} {f : F}
    {x : A} {xs : List A} (h : TotalOn fI f (x :: xs)) :
    (∃ y, fI.call_mut f x = ok (y, f)) ∧ TotalOn fI f xs :=
  ⟨h x (by simp), fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- Totality gives a pure function, when the result type is inhabited. -/
theorem TotalOn.exists_pure {F A B : Type _} {fI : core.ops.function.FnMut F A B} {f : F}
    {l : List A} [Nonempty B] (h : TotalOn fI f l) : ∃ g : A → B, PureOn fI f g l := by
  classical
  refine ⟨fun x => if hx : ∃ y, fI.call_mut f x = ok (y, f) then hx.choose else Classical.arbitrary B, ?_⟩
  intro x hx
  have hx' := h x hx
  show fI.call_mut f x = ok ((if hx : ∃ y, fI.call_mut f x = ok (y, f) then hx.choose else
    Classical.arbitrary B), f)
  simp only [hx', ↓reduceDIte]
  exact hx'.choose_spec

/-! ## `loop` -/

theorem loop_unfold {α β : Type _} (body : α → RustM (ControlFlow α β)) (x : α) :
    loop body x = (body x >>= fun r => match r with
      | ControlFlow.cont x => loop body x
      | ControlFlow.done x => ok x) := by
  rw [loop.eq_1]; rfl


/-! ## Sources -/

theorem slice_iter_next_cons {T : Type _} (s : core.slice.iter.Iter T) (x : T) (xs : List T)
    (hs : (s : Slice T).val = x :: xs) :
    ∃ s' : core.slice.iter.Iter T,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s = ok (some x, s') ∧
      (s' : Slice T).val = xs := by
  have h0 : ¬ (s : Slice T).len = 0#usize := by
    intro h; have := congrArg UScalar.val h; simp [Slice.len_val, Slice.length, hs] at this
  have hlen : xs.length ≤ Usize.max := by
    have := Slice.length_ineq (s : Slice T); simp [hs] at this; omega
  refine ⟨Slice.from xs hlen, ?_, by simp⟩
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
  simp only [rust_primitives.sequence.seq_len, bind_ok, h0, ite_false]
  unfold rust_primitives.sequence.seq_remove
  have hpos : (0#usize).val < (s : Slice T).val.length := by simp [hs]
  simp only [hpos, ↓reduceDIte, bind_ok]
  simp [hs]

theorem slice_iter_next_nil {T : Type _} (s : core.slice.iter.Iter T)
    (hs : (s : Slice T).val = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s = ok (none, s) := by
  have h0 : (s : Slice T).len = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len_val, Slice.length, hs]
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
  simp [rust_primitives.sequence.seq_len, h0]

theorem vec_iter_next_cons {T : Type _} (s : alloc.vec.into_iter.IntoIter T) (x : T) (xs : List T)
    (hs : (s : Slice T).val = x :: xs) :
    ∃ s' : alloc.vec.into_iter.IntoIter T,
      alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next s = ok (some x, s') ∧
      (s' : Slice T).val = xs := by
  have h0 : ¬ (s : Slice T).len = 0#usize := by
    intro h; have := congrArg UScalar.val h; simp [Slice.len_val, Slice.length, hs] at this
  have hlen : xs.length ≤ Usize.max := by
    have := Slice.length_ineq (s : Slice T); simp [hs] at this; omega
  refine ⟨Slice.from xs hlen, ?_, by simp⟩
  unfold alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  simp only [rust_primitives.sequence.seq_len, bind_ok, h0, ite_false]
  unfold rust_primitives.sequence.seq_remove
  have hpos : (0#usize).val < (s : Slice T).val.length := by simp [hs]
  simp only [hpos, ↓reduceDIte, bind_ok]
  simp [hs]

theorem vec_iter_next_nil {T : Type _} (s : alloc.vec.into_iter.IntoIter T)
    (hs : (s : Slice T).val = []) :
    alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next s = ok (none, s) := by
  have h0 : (s : Slice T).len = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len_val, Slice.length, hs]
  unfold alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  simp [rust_primitives.sequence.seq_len, h0]

/-- The slice iterator yields the elements of the underlying slice. -/
theorem yields_iter_of_val {T : Type _} (l : List T) :
    ∀ (s : core.slice.iter.Iter T), (s : Slice T).val = l →
      Yields (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) s l := by
  induction l with
  | nil => intro s hs; exact ⟨s, slice_iter_next_nil s hs⟩
  | cons x xs ih =>
    intro s hs
    obtain ⟨s', h, hs'⟩ := slice_iter_next_cons s x xs hs
    exact ⟨s', h, ih s' hs'⟩

theorem yields_slice_iter {T : Type _} (l : List T) (s : Slice T) (hs : s.val = l) :
    ∃ it, core.slice.Slice.iter s = ok it ∧
      Yields (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it l := by
  unfold core.slice.Slice.iter
  simp only [rust_primitives.sequence.seq_from_slice]
  exact ⟨s, by simp, yields_iter_of_val l s hs⟩

/-- `(&slice).into_iter()`. -/
theorem yields_slice_into_iter {T : Type _} (l : List T) (s : Slice T) (hs : s.val = l) :
    ∃ it, core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter s = ok it ∧
      Yields (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it l := by
  unfold core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  obtain ⟨it, h, hy⟩ := yields_slice_iter l s hs
  exact ⟨it, by simp [h], hy⟩

/-- `(&vec).into_iter()`. -/
theorem yields_vec_ref_into_iter {T : Type _} (v : alloc.vec.Vec T) :
    ∃ it, alloc.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter v = ok it ∧
      Yields (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it
        (v : Slice T).val := by
  unfold alloc.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  obtain ⟨it, h, hy⟩ := yields_slice_iter (v : Slice T).val (v : Slice T) rfl
  refine ⟨it, ?_, hy⟩
  simp only [alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, bind_ok]
  exact h

/-- `vec.into_iter()` yields the elements of the vector. -/
theorem yields_vec_into_iter_of_val {T : Type _} (l : List T) :
    ∀ (v : alloc.vec.into_iter.IntoIter T), (v : Slice T).val = l →
      Yields (alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T) v l := by
  induction l with
  | nil => intro s hs; exact ⟨s, vec_iter_next_nil s hs⟩
  | cons x xs ih =>
    intro s hs
    obtain ⟨s', h, hs'⟩ := vec_iter_next_cons s x xs hs
    exact ⟨s', h, ih s' hs'⟩

theorem yields_vec_into_iter {T : Type _} (v : alloc.vec.Vec T) :
    ∃ it, alloc.vec.Vec.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter v = ok it ∧
      Yields (alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T) it
        (v : Slice T).val := by
  refine ⟨v, rfl, yields_vec_into_iter_of_val _ v rfl⟩

/-- `Option::into_iter` yields the pending item. -/
theorem yields_option_into_iter {A : Type _} (o : Option A) :
    Yields (core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator A) ⟨o⟩ o.toList := by
  cases o <;>
    simp [Yields, core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator,
      core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]

/-- `iter::once(x)` / `Option::iter` yield the pending item. -/
theorem yields_once {A : Type _} (o : Option A) :
    Yields (core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator A) ⟨o⟩ o.toList := by
  cases o <;>
    simp [Yields, core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator,
      core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next]

theorem yields_option_iter {A : Type _} (o : Option A) :
    Yields (core.option.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAA A) ⟨o⟩ o.toList := by
  cases o <;>
    simp [Yields, core.option.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAA,
      core.option.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAA.next]

/-- `Iterator::into_iter` of an iterator (the blanket `IntoIterator`). -/
theorem yields_blanket_into_iter {I Item : Type _} (inst : core.iter.traits.iterator.Iterator I Item)
    (it : I) :
    (core.iter.traits.collect.IntoIterator.Blanket inst).into_iter it = ok it := rfl

end openmls
