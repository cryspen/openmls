/- Finite iterators and state-keeping closures: the preconditions of the loop and consumer specs.

- `IterFin iI it`: `it` yields a list whose length fits a `usize` (so `count`/`enumerate`/`collect`
  cannot overflow); `IterY iI it`: `it` yields some list; `IterInv iI n it`: it yields a list of
  length `n` (the loop invariant, `loop_pf` of `Std/Triple.lean`);
- `Keeps fI f`: the closure `f` returns and keeps its (shared-borrow) state;
- closure lemmas through the adapters (`fin_map`, `fin_filter`, `fin_filterMap`, `fin_enumerate`,
  `y_map`, `y_filterMap`, ...), and the `@[spec]`s of the consumers stated with them:
  `Filter::next`, `fold`, `chain`, `find`, `collect` into `HashSet` / `Result<HashSet, _>`,
  `peekable` / `peek` on a fresh `Peekable`; `PeekYields` (a `Peekable` state, peeked item included,
  yields a list) and its `peek` / `next` lemmas;
- the slice / `Vec` `IntoIter` `next` specs, as the shape of the remaining slice.
Nothing here is assumed. -/
import OpenmlsFull.Verification.Std.Consumers
import OpenmlsFull.Verification.Std.Collections
import OpenmlsFull.Verification.Std.Triple
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000
namespace openmls

/-! ## Finiteness predicates -/

/-- The invariant of a loop over an iterator: the iterator still yields a list of length `n`. -/
def IterInv {I Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item) (n : Nat) (it : I) :
    Prop := ∃ l, Yields iI it l ∧ l.length = n

/-- The iterator `it` is finite: it yields some list (then stops), without panicking, and the
list's length fits a `usize` (so `count`/`collect` do not overflow). -/
def IterFin {I Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item) (it : I) : Prop :=
  ∃ l, Yields iI it l ∧ l.length ≤ Usize.max

/-- The iterator `it` yields some finite list (then stops), without panicking. -/
def IterY {I Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item) (it : I) : Prop :=
  ∃ l, Yields iI it l

theorem IterFin.inv {I Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item} {it : I}
    (h : IterFin iI it) : ∃ n, IterInv iI n it := by
  obtain ⟨l, hl, -⟩ := h; exact ⟨l.length, l, hl, rfl⟩

theorem IterY.inv {I Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item} {it : I}
    (h : IterY iI it) : ∃ n, IterInv iI n it := by
  obtain ⟨l, hl⟩ := h; exact ⟨l.length, l, hl, rfl⟩

theorem IterFin.toY {I Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item} {it : I}
    (h : IterFin iI it) : IterY iI it := by
  obtain ⟨l, hl, -⟩ := h; exact ⟨l, hl⟩

/-- A closure call that returns and keeps its (shared-borrow) state. -/
def Keeps {F A B : Type _} (fI : core.ops.function.FnMut F A B) (f : F) : Prop :=
  ∀ x, ∃ y, fI.call_mut f x = ok (y, f)

theorem Keeps.of_triple {F A B : Type _} {fI : core.ops.function.FnMut F A B} {f : F}
    (h : ∀ x, ⦃ ⌜ True ⌝ ⦄ fI.call_mut f x ⦃ ⇓ r => ⌜ r.2 = f ⌝ ⦄) : Keeps fI f := by
  intro x
  obtain ⟨⟨y, f'⟩, h1, h2⟩ := Aeneas.Std.triple_iff_exists_ok.1 (h x)
  simp only at h2; subst h2; exact ⟨y, h1⟩

theorem Keeps.totalOn {F A B : Type _} {fI : core.ops.function.FnMut F A B} {f : F}
    (h : Keeps fI f) (l : List A) : TotalOn fI f l := fun x _ => h x

/-- The precondition of the `all`/`any` specs, from finiteness and a state-keeping closure. -/
theorem pre_of_fin_keeps {I F Item B : Type _} {iI : core.iter.traits.iterator.Iterator I Item}
    {fI : core.ops.function.FnMut F Item B} {it : I} {f : F} (h : IterFin iI it) (hk : Keeps fI f) :
    ∃ l, Yields iI it l ∧ TotalOn fI f l := by
  obtain ⟨l, hl, -⟩ := h; exact ⟨l, hl, hk.totalOn l⟩

/-! ## Sources and adapters -/

theorem fin_slice_iter {T : Type _} (it : core.slice.iter.Iter T) :
    IterFin (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it :=
  ⟨_, yields_iter_of_val _ it rfl, (it : Slice T).property⟩

theorem y_option_into_iter {A : Type _} (x : core.option.IntoIter A) :
    IterY (core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator A) x :=
  ⟨_, yields_option_into_iter x.1⟩

theorem y_vec_into_iter {T : Type _} (x : alloc.vec.into_iter.IntoIter T) :
    IterY (alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T) x :=
  ⟨_, yields_vec_into_iter_of_val _ x rfl⟩

theorem yields_map_keeps {I O F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item O) (f : F) (hf : Keeps fI f) :
    ∀ (l : List Item) (it : I), Yields iI it l →
      ∃ l' : List O, l'.length = l.length ∧
        Yields (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator iI fI) ⟨it, f⟩ l' := by
  intro l
  induction l with
  | nil =>
    intro it ⟨it', h⟩
    exact ⟨[], rfl, ⟨it', f⟩, by simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, h]⟩
  | cons x xs ih =>
    intro it ⟨it', h, hy⟩
    obtain ⟨y, hy1⟩ := hf x
    obtain ⟨l', hl', hy'⟩ := ih it' hy
    exact ⟨y :: l', by simp [hl'], ⟨it', f⟩, by
      simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, h, hy1], hy'⟩

theorem fin_map {I O F Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item}
    {fI : core.ops.function.FnMut F Item O}
    (it : core.iter.adapters.map.Map I F) (h : IterFin iI it.iter) (hf : Keeps fI it.f) :
    IterFin (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator iI fI) it := by
  obtain ⟨l, hl, hb⟩ := h
  obtain ⟨l', h', hy⟩ := yields_map_keeps iI fI it.f hf l it.iter hl
  exact ⟨l', hy, by omega⟩

theorem fin_filterMap {I B F Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item}
    {fI : core.ops.function.FnMut F Item (core.option.Option B)}
    (it : core.iter.adapters.filter_map.FilterMap I F) (h : IterFin iI it.iter) (hf : Keeps fI it.f) :
    IterFin (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator iI fI) it := by
  obtain ⟨l, hl, hb⟩ := h
  obtain ⟨l', h', hy⟩ := yields_filterMap_total iI fI it.f l it.iter hl (hf.totalOn l)
  exact ⟨l', hy, by omega⟩

theorem fin_filter {I F Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item}
    {fI : core.ops.function.FnMut F Item Bool}
    (it : core.iter.adapters.filter.Filter I F) (h : IterFin iI it.iter) (hf : Keeps fI it.predicate) :
    IterFin (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator iI fI) it := by
  obtain ⟨l, hl, hb⟩ := h
  obtain ⟨l', h', hy⟩ := yields_filter_total iI fI it.predicate l it.iter hl (hf.totalOn l)
  exact ⟨l', hy, by omega⟩

/-- A fresh `enumerate()` of a finite iterator whose length fits a `usize`. -/
theorem fin_enumerate {I Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item}
    (it : I) (c : Std.Usize) (l : List Item) (hl : Yields iI it l) (hc : c.val + l.length ≤ Usize.max) :
    IterFin (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item iI)
      ⟨it, c⟩ :=
  ⟨_, yields_enumerate iI l it c hc hl, by rw [enumFromU_length]; omega⟩

theorem fin_enumerate0 {I Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item} (it : I)
    (h : IterFin iI it) :
    IterFin (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item iI)
      ⟨it, 0#usize⟩ := by
  obtain ⟨l, hl, hb⟩ := h
  exact fin_enumerate it 0#usize l hl (by simp; omega)

theorem y_map {I O F Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item}
    {fI : core.ops.function.FnMut F Item O}
    (it : core.iter.adapters.map.Map I F) (h : IterY iI it.iter) (hf : Keeps fI it.f) :
    IterY (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator iI fI) it := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', -, hy⟩ := yields_map_keeps iI fI it.f hf l it.iter hl
  exact ⟨l', hy⟩

theorem y_filterMap {I B F Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item}
    {fI : core.ops.function.FnMut F Item (core.option.Option B)}
    (it : core.iter.adapters.filter_map.FilterMap I F) (h : IterY iI it.iter) (hf : Keeps fI it.f) :
    IterY (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator iI fI) it := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', -, hy⟩ := yields_filterMap_total iI fI it.f l it.iter hl (hf.totalOn l)
  exact ⟨l', hy⟩

/-- A `Filter` over a slice iterator, with a state-keeping predicate, yields a list that fits a
`usize`. -/
theorem yields_filter_slice_len {T G : Type _} (gI : core.ops.function.FnMut G T Bool) (g : G)
    (it : core.slice.iter.Iter T) (hg : Keeps gI g) :
    ∃ l, Yields (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) gI) ⟨it, g⟩ l ∧
      l.length ≤ Usize.max :=
  fin_filter (iI := core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) ⟨it, g⟩
    (fin_slice_iter it) hg

/-- A `Filter` over a slice iterator, with a state-keeping predicate, yields some list. -/
theorem yields_filter_slice {T G : Type _} (gI : core.ops.function.FnMut G T Bool) (g : G)
    (it : core.slice.iter.Iter T) (hg : Keeps gI g) :
    ∃ l, Yields (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) gI) ⟨it, g⟩ l :=
  (yields_filter_slice_len gI g it hg).imp fun _ h => h.1

/-- A `Filter` over a `Map` over a slice iterator, with state-keeping closures, yields some list. -/
theorem yields_filter_map_slice {T O F G : Type _}
    (fI : core.ops.function.FnMut F T O) (f : F) (gI : core.ops.function.FnMut G O Bool) (g : G)
    (it : core.slice.iter.Iter T) (hf : Keeps fI f) (hg : Keeps gI g) :
    ∃ l, Yields (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) fI) gI)
      ⟨⟨it, f⟩, g⟩ l := by
  obtain ⟨l, hl, -⟩ := fin_filter (fI := gI)
    (⟨⟨it, f⟩, g⟩ : core.iter.adapters.filter.Filter (core.iter.adapters.map.Map (core.slice.iter.Iter T) F) G)
    (fin_map (fI := fI) ⟨it, f⟩ (fin_slice_iter it) hf) hg
  exact ⟨l, hl⟩

/-- `iter().copied()` over a slice iterator yields some list. -/
theorem yields_copied_slice {T : Type} (cp : core.marker.Copy T)
    (c : core.iter.adapters.copied.Copied (core.slice.iter.Iter T)) :
    ∃ l, Yields (core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) cp) c l :=
  ⟨_, copied_yields _ cp _ c.iter (yields_iter_of_val _ c.iter rfl)⟩

/-! ## `next` -/

/-- `next` on a finite iterator returns, and the rest is finite. -/
theorem next_fin {I Item : Type _} {iI : core.iter.traits.iterator.Iterator I Item} {it : I}
    (h : IterFin iI it) :
    ∃ r, iI.next it = ok r ∧ (∀ x, r.1 = some x → IterFin iI r.2) := by
  obtain ⟨l, hl, hb⟩ := h
  rcases hl.next_cases with ⟨it', hn⟩ | ⟨x, it', xs, rfl, hn, hy⟩
  · exact ⟨_, hn, by simp⟩
  · exact ⟨_, hn, fun _ _ => ⟨xs, hy, by simp at hb; omega⟩⟩

@[spec] theorem filter_next_spec {I F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (it : core.iter.adapters.filter.Filter I F) :
    ⦃ ⌜ IterFin (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator iI fI) it ⌝ ⦄
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next iI fI it
    ⦃ ⇓ r => ⌜ ∀ x, r.1 = some x →
      IterFin (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator iI fI) r.2 ⌝ ⦄ := by
  apply SPred.pure_elim'
  intro h
  obtain ⟨r, hr, hp⟩ := next_fin h
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, hp⟩

/-- `next` of a slice iterator: the shape of the remaining slice. -/
@[spec] theorem slice_iter_next_spec {T : Type _} (it : core.slice.iter.Iter T) :
    ⦃ ⌜ True ⌝ ⦄ core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it
    ⦃ ⇓ r => ⌜ match r.1 with
      | none => (it : Slice T).val = [] ∧ r.2 = it
      | some x => (it : Slice T).val = x :: (r.2 : Slice T).val ⌝ ⦄ := by
  rcases h : (it : Slice T).val with _ | ⟨x, xs⟩
  · refine Aeneas.Std.triple_iff_exists_ok.2 ⟨_, slice_iter_next_nil it h, ⟨rfl, rfl⟩⟩
  · obtain ⟨s', hs', hv⟩ := slice_iter_next_cons it x xs h
    exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, hs', by simp [hv]⟩

/-- `next` of a `Vec` `IntoIter`: the shape of the remaining vector. -/
@[spec] theorem vec_into_iter_next_spec {T : Type _} (it : alloc.vec.into_iter.IntoIter T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it
    ⦃ ⇓ r => ⌜ match r.1 with
      | none => (it : Slice T).val = [] ∧ r.2 = it
      | some x => (it : Slice T).val = x :: (r.2 : Slice T).val ⌝ ⦄ := by
  rcases h : (it : Slice T).val with _ | ⟨x, xs⟩
  · refine Aeneas.Std.triple_iff_exists_ok.2 ⟨_, vec_iter_next_nil it h, ⟨rfl, rfl⟩⟩
  · obtain ⟨s', hs', hv⟩ := vec_iter_next_cons it x xs h
    exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, hs', by simp [hv]⟩

/-- `Vec::into_iter` keeps the elements. -/
@[spec] theorem vec_into_iter_spec {T : Type _} (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter v
    ⦃ ⇓ r => ⌜ (r : Slice T).val = (v : Slice T).val ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.2 ⟨v, rfl, rfl⟩

/-! ## Consumers -/

/-- `fold` returns on a finite iterator with a total, state-keeping closure. -/
theorem fold_ok {I B F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F (B × Item) B) (it : I) (init : B) (f : F)
    (h : IterFin iI it) (hk : Keeps fI f) :
    ∃ r, core.iter.traits.iterator.Iterator.fold.default iI fI it init f = ok r := by
  classical
  obtain ⟨l, hl, -⟩ := h
  let g : B → Item → B := fun b x => if hx : ∃ y, fI.call_mut f (b, x) = ok (y, f) then hx.choose else b
  refine ⟨_, iterator_fold_default_yields iI fI g l it f init hl fun b x _ => ?_⟩
  have hx := hk (b, x)
  simp only [g, hx, ↓reduceDIte]
  exact hx.choose_spec

@[spec] theorem fold_spec {I B F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F (B × Item) B) (it : I) (init : B) (f : F) :
    ⦃ ⌜ IterFin iI it ∧ Keeps fI f ⌝ ⦄
    core.iter.traits.iterator.Iterator.fold.default iI fI it init f ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply SPred.pure_elim'
  rintro ⟨h, hk⟩
  obtain ⟨r, hr⟩ := fold_ok iI fI it init f h hk
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, trivial⟩

/-- `a.chain(u)`: finite when both sides are. -/
@[spec] theorem chain_default_spec {A U Item B : Type _}
    (iA : core.iter.traits.iterator.Iterator A Item)
    (iU : core.iter.traits.collect.IntoIterator U Item B) (a : A) (u : U) :
    ⦃ ⌜ IterY iA a ∧ (∀ b, IterY iU.iteratorIteratorInst b) ∧ ∃ b, iU.into_iter u = ok b ⌝ ⦄
    core.iter.traits.iterator.Iterator.chain.default iA iU a u
    ⦃ ⇓ c => ⌜ IterY (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator iA
        iU.iteratorIteratorInst) c ⌝ ⦄ := by
  apply SPred.pure_elim'
  rintro ⟨⟨la, ha⟩, hb, b, hbu⟩
  obtain ⟨lb, hlb⟩ := hb b
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, iterator_chain_default_eq iA iU a u b hbu,
    _, yields_chain iA _ b lb hlb la a ha⟩

@[spec] theorem iterator_find_default_total_spec {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F Item Bool)
    (it : I) (f : F) :
    ⦃ ⌜ ∃ l, Yields iI it l ∧ TotalOn fI f l ⌝ ⦄
    core.iter.traits.iterator.Iterator.find.default iI fI it f ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  refine SPred.pure_elim' ?_
  rintro ⟨l, hy, ht⟩
  obtain ⟨r, it', h⟩ := iterator_find_default_total iI fI l it f hy ht
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, h, trivial⟩

/-! ## `collect` into `HashSet` and `Result` -/

/-- `collect::<Result<C, E>>()` returns, when the iterator is finite and the inner `from_iter`
returns on every sequence. -/
theorem collect_result_ok {I A E C : Type}
    (iI : core.iter.traits.iterator.Iterator I (core.result.Result A E))
    (inner : core.iter.traits.collect.FromIterator C A)
    (hinner : ∀ s : rust_primitives.sequence.Seq A, ∃ r, inner.from_iter
      (core.iter.traits.collect.IntoIterator.Blanket (core.result.SeqIter.Insts.CoreIterTraitsIteratorIterator A)) s = ok r)
    (it : I) (h : IterFin iI it) :
    ∃ r, core.iter.traits.iterator.Iterator.collect.default iI
      (core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult E inner) it = ok r := by
  obtain ⟨l, hy, hl⟩ := h
  have hnew : (rust_primitives.sequence.seq_empty A) = ok (Slice.new A) := rfl
  obtain ⟨acc, hacc, -⟩ := result_from_iter_loop_yields iI l it (Slice.new A) (by simpa using hl) hy
  unfold core.iter.traits.iterator.Iterator.collect.default
  simp only [core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult,
    core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter,
    blanket_into_iter_eq, bind_ok, hnew, hacc]
  rcases (collectRes l).1 with _ | e
  · obtain ⟨r, hr⟩ := hinner acc
    exact ⟨_, by simp [hr]; rfl⟩
  · exact ⟨_, by simp; rfl⟩

/-- `collect::<HashSet<_>>()` returns on a finite iterator (total `eq`). -/
theorem hashSet_collect_ok {I T S Hs : Type} (iI : core.iter.traits.iterator.Iterator I T)
    (eqT : core.cmp.Eq T) (hT : core.hash.Hash T) (bh : core.hash.BuildHasher S Hs)
    (dflt : core.default.Default S) (he : EqTotal eqT) (it : I) (l : List T)
    (hy : Yields iI it l) :
    ∃ r, core.iter.traits.iterator.Iterator.collect.default iI
      (std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator eqT hT bh dflt)
      it = ok r :=
  ok_of_pf (triple_pre_elim (hashSet_from_iter_spec eqT hT bh dflt
    (core.iter.traits.collect.IntoIterator.Blanket iI) it) ⟨he, it, l, rfl, hy⟩)

/-- `iter.collect::<HashSet<T>>()`: panic free when `eq` is total and the iterator yields a list. -/
@[spec] theorem hashSet_collect_spec {I T S Hs : Type} (iI : core.iter.traits.iterator.Iterator I T)
    (eqT : core.cmp.Eq T) (hT : core.hash.Hash T) (bh : core.hash.BuildHasher S Hs)
    (dflt : core.default.Default S) (it : I) :
    ⦃ ⌜ EqTotal eqT ∧ ∃ l, Yields iI it l ⌝ ⦄
    core.iter.traits.iterator.Iterator.collect.default iI
      (std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator eqT hT bh dflt) it
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply SPred.pure_elim'
  rintro ⟨he, l, hy⟩
  exact pf_of_ex_ok (hashSet_collect_ok iI eqT hT bh dflt he it l hy)

@[spec] theorem hashSet_collect_result_spec {I T S Hs : Type} (E : Type)
    (iI : core.iter.traits.iterator.Iterator I (core.result.Result T E))
    (eqT : core.cmp.Eq T) (hT : core.hash.Hash T) (bh : core.hash.BuildHasher S Hs)
    (dflt : core.default.Default S) (it : I) :
    ⦃ ⌜ EqTotal eqT ∧ IterFin iI it ⌝ ⦄
    core.iter.traits.iterator.Iterator.collect.default iI
      (core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult E
        (std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator eqT hT bh dflt)) it
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply SPred.pure_elim'
  rintro ⟨he, hf⟩
  refine pf_of_ex_ok (collect_result_ok iI _ (fun s => ?_) it hf)
  exact hashSet_collect_ok _ eqT hT bh dflt he s _ (yields_seqiter_of_val _ s rfl)

/-! ## `Peekable` -/

/-- A fresh `Peekable` over an iterator that yields `l`: `peek` returns (no panic), the peeked item
is the head of `l` (`none` iff `l = []`), and the resulting `Peekable` still yields `l`. -/
theorem peekable_peek_yields {I Item : Type}
    (inst : core.iter.traits.iterator.Iterator I Item) (l : List Item) (it : I)
    (hy : Yields inst it l) :
    ∃ o p, core.iter.adapters.peekable.Peekable.peek inst (⟨it, none⟩ : core.iter.adapters.peekable.Peekable I Item)
        = ok (o, p) ∧
      Yields (core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator inst) p l ∧
      o = l.head? := by
  cases l with
  | nil =>
    obtain ⟨it', hn⟩ := hy
    refine ⟨none, ⟨it', some none⟩, ?_, ⟨⟨it', none⟩, ?_⟩, rfl⟩
    · simp [core.iter.adapters.peekable.Peekable.peek, hn]
    · simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next]
  | cons x xs =>
    obtain ⟨it', hn, hy'⟩ := hy
    refine ⟨some x, ⟨it', some (some x)⟩, ?_, ?_, rfl⟩
    · simp [core.iter.adapters.peekable.Peekable.peek, hn]
    · exact peekable_peeked_yields inst it' x xs hy'

@[spec] theorem peekable_default_spec {I Item : Type}
    (inst : core.iter.traits.iterator.Iterator I Item) (it : I) :
    ⦃ ⌜ True ⌝ ⦄ core.iter.traits.iterator.Iterator.peekable.default inst it
    ⦃ ⇓ p => ⌜ p = ⟨it, none⟩ ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

/-- `peek` on a fresh `Peekable` over an iterator that yields some list (`high`: takes precedence
over `peekable_peek_spec` of `Std/Collections.lean`, which needs `IterTotal` for all states). -/
@[spec high] theorem peekable_peek_fresh_spec {I Item : Type}
    (inst : core.iter.traits.iterator.Iterator I Item) (p : core.iter.adapters.peekable.Peekable I Item) :
    ⦃ ⌜ p.peeked = none ∧ ∃ l, Yields inst p.iter l ⌝ ⦄
    core.iter.adapters.peekable.Peekable.peek inst p
    ⦃ ⇓ r => ⌜ ∃ l, Yields (core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator inst) r.2 l
        ∧ r.1 = l.head? ⌝ ⦄ := by
  apply SPred.pure_elim'
  rintro ⟨hp, l, hy⟩
  obtain ⟨it, pk⟩ := p
  simp only at hp hy
  subst hp
  obtain ⟨o, p', h, hy', ho⟩ := peekable_peek_yields inst l it hy
  exact triple_of_ok_exists ⟨(o, p'), h, l, hy', ho⟩

/-! ## `Peekable` states that yield a list -/

/-- The `Peekable` state `p` yields exactly `l` (`next` repeatedly), then stops. -/
def PeekYields {I Item : Type _} (inst : core.iter.traits.iterator.Iterator I Item)
    (p : core.iter.adapters.peekable.Peekable I Item) (l : List Item) : Prop :=
  match p.peeked with
  | none => Yields inst p.iter l
  | some none => l = []
  | some (some x) => ∃ xs, l = x :: xs ∧ Yields inst p.iter xs

theorem PeekYields.fresh {I Item : Type _} {inst : core.iter.traits.iterator.Iterator I Item}
    {it : I} {l : List Item} (h : Yields inst it l) : PeekYields inst ⟨it, none⟩ l := h

/-- `peek` returns the head of the list and keeps it peeked. -/
theorem PeekYields.peek {I Item : Type _} {inst : core.iter.traits.iterator.Iterator I Item}
    {p : core.iter.adapters.peekable.Peekable I Item} {l : List Item} (h : PeekYields inst p l) :
    ∃ p', core.iter.adapters.peekable.Peekable.peek inst p = ok (l.head?, p') ∧
      p'.peeked = some l.head? ∧ PeekYields inst p' l := by
  obtain ⟨it, pk⟩ := p
  cases pk with
  | none =>
    cases l with
    | nil =>
      obtain ⟨it', hn⟩ := h
      exact ⟨⟨it', some none⟩, by simp [core.iter.adapters.peekable.Peekable.peek, hn], rfl, rfl⟩
    | cons x xs =>
      obtain ⟨it', hn, hy⟩ := h
      exact ⟨⟨it', some (some x)⟩, by simp [core.iter.adapters.peekable.Peekable.peek, hn], rfl,
        ⟨xs, rfl, hy⟩⟩
  | some q =>
    cases q with
    | none =>
      have hl : l = [] := h
      subst hl
      exact ⟨⟨it, some none⟩, by simp [core.iter.adapters.peekable.Peekable.peek], rfl, rfl⟩
    | some x =>
      obtain ⟨xs, rfl, hy⟩ := h
      exact ⟨⟨it, some (some x)⟩, by simp [core.iter.adapters.peekable.Peekable.peek], rfl,
        ⟨xs, rfl, hy⟩⟩

/-- `next` on a state whose head `x` is peeked returns `x`; the rest is yielded afterwards. -/
theorem PeekYields.next_peeked {I Item : Type _} {inst : core.iter.traits.iterator.Iterator I Item}
    {p : core.iter.adapters.peekable.Peekable I Item} {x : Item} {xs : List Item}
    (h : PeekYields inst p (x :: xs)) (hp : p.peeked = some (some x)) :
    ∃ p', core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next inst p
      = ok (some x, p') ∧ PeekYields inst p' xs := by
  obtain ⟨it, pk⟩ := p
  simp only at hp; subst hp
  obtain ⟨xs', hl, hy⟩ := h
  simp only [List.cons.injEq] at hl; obtain ⟨-, rfl⟩ := hl
  exact ⟨⟨it, none⟩, by simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next], hy⟩

end openmls
