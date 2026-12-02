/- Consumers of `Yields` iterators: the `.default` wrappers of the eager `Iterator` methods
(`all, any, find, find_map, position, count, fold`) and `collect` into `Vec<T>` and
`Result<Vec<T>, E>` (CoreModels hax-lean v0.3.34).

Each lemma gives an equation `… = ok r` (hence panic freedom) with the functional content, from
`Yields iI it l` and a closure that is `PureOn` the items. The `@[spec]` triples
(`iterator_*_default_spec`) have the shape `hax_mvcgen` needs: the precondition
`∃ l, Yields … ∧ TotalOn …` is a verification condition the user discharges by giving `l`
(`yields_*` lemmas), the postcondition is `∀ l, Yields … → …` (`Yields.unique` makes `l` unique). -/
import OpenmlsFull.Verification.Std.Adapters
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

/-! ## `collect` into `Vec` -/

theorem vec_from_iter_loop_yields {I T : Type _} (iI : core.iter.traits.iterator.Iterator I T) :
    ∀ (l : List T) (it : I) (res : alloc.vec.Vec T),
      (res : Slice T).val.length + l.length ≤ Usize.max → Yields iI it l →
      ∃ r, alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter_loop iI it res = ok r ∧
        (r : Slice T).val = (res : Slice T).val ++ l := by
  intro l
  induction l with
  | nil =>
    intro it res _ ⟨it', h⟩
    refine ⟨res, ?_, by simp⟩
    rw [alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter_loop.eq_1]
    simp [h]
  | cons x xs ih =>
    intro it res hl ⟨it', h, hy⟩
    simp only [List.length_cons] at hl
    have hp := alloc.vec.Vec.push_spec res x (by omega)
    obtain ⟨res', hres', hres'v⟩ := Aeneas.Std.triple_iff_exists_ok.1 hp
    obtain ⟨r, hr, hrv⟩ := ih it' res' (by simp [hres'v]; omega) hy
    refine ⟨r, ?_, by simp [hrv, hres'v]⟩
    rw [alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter_loop.eq_1]
    simp [h, hres', hr]

theorem yields_seqiter_of_val {T : Type _} (l : List T) :
    ∀ (v : core.result.SeqIter T), (v : Slice T).val = l →
      Yields (core.result.SeqIter.Insts.CoreIterTraitsIteratorIterator T) v l := by
  induction l with
  | nil =>
    intro s hs
    have h0 : (s : Slice T).len = 0#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len_val, Slice.length, hs]
    exact ⟨s, by simp [core.result.SeqIter.Insts.CoreIterTraitsIteratorIterator.next,
      rust_primitives.sequence.seq_len, h0]⟩
  | cons x xs ih =>
    intro s hs
    have h0 : ¬ (s : Slice T).len = 0#usize := by
      intro h; have := congrArg UScalar.val h; simp [Slice.len_val, Slice.length, hs] at this
    have hlen : xs.length ≤ Usize.max := by
      have := Slice.length_ineq (s : Slice T); simp [hs] at this; omega
    have hpos : (0#usize).val < (s : Slice T).val.length := by simp [hs]
    refine ⟨Slice.from xs hlen, ?_, ih _ (by simp)⟩
    simp only [core.result.SeqIter.Insts.CoreIterTraitsIteratorIterator,
      core.result.SeqIter.Insts.CoreIterTraitsIteratorIterator.next]
    simp only [rust_primitives.sequence.seq_len, bind_ok, h0, ite_false]
    unfold rust_primitives.sequence.seq_remove
    simp only [hpos, ↓reduceDIte, bind_ok]
    simp [hs]

/-- What `collect::<Result<Vec<_>, E>>()` computes on the items `l`: the first error, and the
`Ok` values before it (all of them if there is no error). -/
def collectRes {A E : Type _} : List (core.result.Result A E) → Option E × List A
  | [] => (none, [])
  | .Ok a :: xs => ((collectRes xs).1, a :: (collectRes xs).2)
  | .Err e :: _ => (some e, [])

theorem result_from_iter_loop_yields {I A E : Type _}
    (iI : core.iter.traits.iterator.Iterator I (core.result.Result A E)) :
    ∀ (l : List (core.result.Result A E)) (it : I) (res : rust_primitives.sequence.Seq A),
      (res : Slice A).val.length + l.length ≤ Usize.max → Yields iI it l →
      ∃ acc, core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter_loop iI it res =
        ok ((collectRes l).1, acc) ∧ (acc : Slice A).val = (res : Slice A).val ++ (collectRes l).2 := by
  intro l
  induction l with
  | nil =>
    intro it res _ ⟨it', h⟩
    refine ⟨res, ?_, by simp [collectRes]⟩
    rw [core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter_loop.eq_1]
    simp [h, collectRes]
  | cons x xs ih =>
    intro it res hl ⟨it', h, hy⟩
    simp only [List.length_cons] at hl
    cases x with
    | Err e =>
      refine ⟨res, ?_, by simp [collectRes]⟩
      rw [core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter_loop.eq_1]
      simp [h, collectRes]
    | Ok a =>
      have hp := alloc.vec.Vec.push_spec res a (by omega)
      obtain ⟨res', hres', hres'v⟩ := Aeneas.Std.triple_iff_exists_ok.1 hp
      obtain ⟨acc, hr, hrv⟩ := ih it' res' (by simp [hres'v]; omega) hy
      refine ⟨acc, ?_, by simp [hrv, hres'v, collectRes]⟩
      rw [core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter_loop.eq_1]
      have hp' : rust_primitives.sequence.seq_push res a = ok res' := by
        simpa [alloc.vec.Vec.push] using hres'
      simp [h, hp', hr, collectRes]

/-- `Vec::from_iter(it)` for an iterator that yields `l` (given the `IntoIterator` conversion). -/
theorem vec_from_iter_yields {I It T : Type _} (inst : core.iter.traits.collect.IntoIterator I T It)
    (i : I) (it : It) (l : List T) (hinto : inst.into_iter i = ok it)
    (hy : Yields inst.iteratorIteratorInst it l) (hl : l.length ≤ Usize.max) :
    ∃ r, alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter inst i = ok r ∧
      (r : Slice T).val = l := by
  have hnew : (alloc.vec.Vec.new T) = ok (Slice.new T) := by
    simp [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty]
  obtain ⟨r, hr, hrv⟩ := vec_from_iter_loop_yields inst.iteratorIteratorInst l it (Slice.new T)
    (by simpa using hl) hy
  refine ⟨r, ?_, by simpa using hrv⟩
  unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter
  simp only [hnew, bind_ok, hinto]
  exact hr

/-- `iter.collect::<Vec<T>>()`. -/
theorem collect_vec_yields {I T : Type _} (iI : core.iter.traits.iterator.Iterator I T)
    (it : I) (l : List T) (hy : Yields iI it l) (hl : l.length ≤ Usize.max) :
    ∃ r, core.iter.traits.iterator.Iterator.collect.default iI
        (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator T) it = ok r ∧
      (r : Slice T).val = l := by
  unfold core.iter.traits.iterator.Iterator.collect.default
  exact vec_from_iter_yields (core.iter.traits.collect.IntoIterator.Blanket iI) it it l rfl hy hl

theorem blanket_into_iter_eq {I Item : Type _} (inst : core.iter.traits.iterator.Iterator I Item)
    (it : I) : core.iter.traits.collect.IntoIterator.Blanket.into_iter inst it = ok it := rfl

/-- `iter.collect::<Result<Vec<T>, E>>()`: the first error, else the vector of the values. -/
theorem collect_result_vec_yields {I A E : Type _}
    (iI : core.iter.traits.iterator.Iterator I (core.result.Result A E))
    (it : I) (l : List (core.result.Result A E)) (hy : Yields iI it l) (hl : l.length ≤ Usize.max) :
    ∃ r, core.iter.traits.iterator.Iterator.collect.default iI
        (core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult E
          (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator A)) it = ok r ∧
      match (collectRes l).1 with
      | some e => r = core.result.Result.Err e
      | none => ∃ v : alloc.vec.Vec A, r = core.result.Result.Ok v ∧ (v : Slice A).val = (collectRes l).2 := by
  have hnew : (rust_primitives.sequence.seq_empty A) = ok (Slice.new A) := rfl
  obtain ⟨acc, hacc, haccv⟩ := result_from_iter_loop_yields iI l it (Slice.new A) (by simpa using hl) hy
  unfold core.iter.traits.iterator.Iterator.collect.default
  simp only [core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult,
    core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter,
    yields_blanket_into_iter, blanket_into_iter_eq, bind_ok, hnew, hacc]
  rcases hc : (collectRes l).1 with _ | e
  · have hlen : (acc : Slice A).val.length ≤ Usize.max := by
      have := Slice.length_ineq (acc : Slice A); exact this
    obtain ⟨v, hv, hvv⟩ := vec_from_iter_yields
      (core.iter.traits.collect.IntoIterator.Blanket (core.result.SeqIter.Insts.CoreIterTraitsIteratorIterator A))
      acc acc (acc : Slice A).val rfl (yields_seqiter_of_val _ acc rfl) hlen
    refine ⟨core.result.Result.Ok v, ?_, v, rfl, by simpa [haccv] using hvv⟩
    simp [hv]
  · refine ⟨core.result.Result.Err e, ?_, rfl⟩
    simp

/-! ## The eager `Iterator` methods (`.default` wrappers of the loops) -/

theorem iterator_all_default_yields {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F Item Bool)
    (g : Item → Bool) (l : List Item) (it : I) (f : F) (hy : Yields iI it l) (hf : PureOn fI f g l) :
    ∃ it', core.iter.traits.iterator.Iterator.all.default iI fI it f =
      ok (decide (∀ x ∈ l, g x = true), it') := by
  unfold core.iter.traits.iterator.Iterator.all.default core.iter.traits.iterator.iter_all
  exact iter_all_loop_yields iI fI g l it f hy hf

theorem iterator_any_default_yields {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F Item Bool)
    (g : Item → Bool) (l : List Item) (it : I) (f : F) (hy : Yields iI it l) (hf : PureOn fI f g l) :
    ∃ it', core.iter.traits.iterator.Iterator.any.default iI fI it f =
      ok (decide (∃ x ∈ l, g x = true), it') := by
  unfold core.iter.traits.iterator.Iterator.any.default core.iter.traits.iterator.iter_any
  exact iter_any_loop_yields iI fI g l it f hy hf

theorem iterator_find_default_yields {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F Item Bool)
    (g : Item → Bool) (l : List Item) (it : I) (f : F) (hy : Yields iI it l) (hf : PureOn fI f g l) :
    ∃ it', core.iter.traits.iterator.Iterator.find.default iI fI it f = ok (l.find? g, it') := by
  unfold core.iter.traits.iterator.Iterator.find.default core.iter.traits.iterator.iter_find
  exact iter_find_loop_yields iI fI g l it f hy hf

theorem iterator_find_map_default_yields {I B F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item (core.option.Option B))
    (g : Item → Option B) (l : List Item) (it : I) (f : F) (hy : Yields iI it l)
    (hf : PureOn fI f g l) :
    ∃ it', core.iter.traits.iterator.Iterator.find_map.default iI fI it f =
      ok (l.findSome? g, it') := by
  unfold core.iter.traits.iterator.Iterator.find_map.default core.iter.traits.iterator.iter_find_map
  exact iter_find_map_loop_yields iI fI g l it f hy hf

theorem iterator_position_default_yields {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F Item Bool)
    (g : Item → Bool) (l : List Item) (it : I) (f : F) (hy : Yields iI it l)
    (hf : PureOn fI f g l) (hl : l.length ≤ Usize.max) :
    ∃ it', core.iter.traits.iterator.Iterator.position.default iI fI it f =
      ok ((l.findIdx? g).map (fun k => usz k), it') := by
  unfold core.iter.traits.iterator.Iterator.position.default core.iter.traits.iterator.iter_position
  obtain ⟨it', h⟩ := iter_position_loop_yields iI fI g l it f 0#usize (by simpa using hl) hy hf
  exact ⟨it', by simpa using h⟩

theorem iterator_count_default_yields {I Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (l : List Item) (it : I)
    (hy : Yields iI it l) (hl : l.length ≤ Usize.max) :
    ∃ r, core.iter.traits.iterator.Iterator.count.default iI it = ok r ∧ r.val = l.length := by
  unfold core.iter.traits.iterator.Iterator.count.default core.iter.traits.iterator.iter_count
  obtain ⟨r, hr, hrv⟩ := iter_count_loop_yields iI l it 0#usize (by simpa using hl) hy
  exact ⟨r, hr, by simpa using hrv⟩

theorem iterator_fold_default_yields {I B F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F (B × Item) B)
    (h : B → Item → B) (l : List Item) (it : I) (f : F) (init : B) (hy : Yields iI it l)
    (hf : ∀ b, ∀ x ∈ l, fI.call_mut f (b, x) = ok (h b x, f)) :
    core.iter.traits.iterator.Iterator.fold.default iI fI it init f = ok (l.foldl h init) := by
  unfold core.iter.traits.iterator.Iterator.fold.default core.iter.traits.iterator.iter_fold
  exact iter_fold_loop_yields iI fI h l it f init hy hf

/-! ### `@[spec]` triples (for `hax_mvcgen`) -/

@[spec] theorem iterator_all_default_spec {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F Item Bool)
    (it : I) (f : F) :
    ⦃ ⌜ ∃ l, Yields iI it l ∧ TotalOn fI f l ⌝ ⦄
    core.iter.traits.iterator.Iterator.all.default iI fI it f
    ⦃ ⇓ r => ⌜ ∀ l, Yields iI it l → (r.1 = true ↔ ∀ x ∈ l, fI.call_mut f x = ok (true, f)) ⌝ ⦄ := by
  refine SPred.pure_elim' ?_
  rintro ⟨l0, hy0, ht⟩
  obtain ⟨g, hg⟩ := ht.exists_pure
  obtain ⟨it', h⟩ := iterator_all_default_yields iI fI g l0 it f hy0 hg
  refine Aeneas.Std.triple_iff_exists_ok.2 ⟨_, h, ?_⟩
  intro l hy
  obtain rfl := hy.unique hy0
  simp only [decide_eq_true_eq]
  constructor
  · intro hall x hx; rw [hg x hx, hall x hx]
  · intro hall x hx
    have := hall x hx
    rw [hg x hx] at this
    simpa using this

@[spec] theorem iterator_any_default_spec {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F Item Bool)
    (it : I) (f : F) :
    ⦃ ⌜ ∃ l, Yields iI it l ∧ TotalOn fI f l ⌝ ⦄
    core.iter.traits.iterator.Iterator.any.default iI fI it f
    ⦃ ⇓ r => ⌜ ∀ l, Yields iI it l → (r.1 = true ↔ ∃ x ∈ l, fI.call_mut f x = ok (true, f)) ⌝ ⦄ := by
  refine SPred.pure_elim' ?_
  rintro ⟨l0, hy0, ht⟩
  obtain ⟨g, hg⟩ := ht.exists_pure
  obtain ⟨it', h⟩ := iterator_any_default_yields iI fI g l0 it f hy0 hg
  refine Aeneas.Std.triple_iff_exists_ok.2 ⟨_, h, ?_⟩
  intro l hy
  obtain rfl := hy.unique hy0
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, hgx⟩; exact ⟨x, hx, by rw [hg x hx, hgx]⟩
  · rintro ⟨x, hx, hgx⟩
    rw [hg x hx] at hgx
    exact ⟨x, hx, by simpa using hgx⟩

@[spec] theorem iterator_count_default_spec {I Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (it : I) :
    ⦃ ⌜ ∃ l, Yields iI it l ∧ l.length ≤ Usize.max ⌝ ⦄
    core.iter.traits.iterator.Iterator.count.default iI it
    ⦃ ⇓ r => ⌜ ∀ l, Yields iI it l → r.val = l.length ⌝ ⦄ := by
  refine SPred.pure_elim' ?_
  rintro ⟨l0, hy0, hl⟩
  obtain ⟨r, hr, hrv⟩ := iterator_count_default_yields iI l0 it hy0 hl
  refine Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, ?_⟩
  intro l hy
  obtain rfl := hy.unique hy0
  exact hrv

@[spec] theorem iterator_collect_vec_default_spec {I T : Type _}
    (iI : core.iter.traits.iterator.Iterator I T) (it : I) :
    ⦃ ⌜ ∃ l, Yields iI it l ∧ l.length ≤ Usize.max ⌝ ⦄
    core.iter.traits.iterator.Iterator.collect.default iI
      (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator T) it
    ⦃ ⇓ r => ⌜ ∀ l, Yields iI it l → (r : Slice T).val = l ⌝ ⦄ := by
  refine SPred.pure_elim' ?_
  rintro ⟨l0, hy0, hl⟩
  obtain ⟨r, hr, hrv⟩ := collect_vec_yields iI it l0 hy0 hl
  refine Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, ?_⟩
  intro l hy
  obtain rfl := hy.unique hy0
  exact hrv

/-! ### Panic freedom when the closure calls are only known to return -/

theorem iterator_find_default_total {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F Item Bool)
    (l : List Item) (it : I) (f : F) (hy : Yields iI it l) (hf : TotalOn fI f l) :
    ∃ r it', core.iter.traits.iterator.Iterator.find.default iI fI it f = ok (r, it') := by
  obtain ⟨g, hg⟩ := hf.exists_pure
  obtain ⟨it', h⟩ := iterator_find_default_yields iI fI g l it f hy hg
  exact ⟨_, it', h⟩

theorem iterator_find_map_default_total {I B F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item (core.option.Option B))
    (l : List Item) (it : I) (f : F) (hy : Yields iI it l) (hf : TotalOn fI f l) :
    ∃ r it', core.iter.traits.iterator.Iterator.find_map.default iI fI it f = ok (r, it') := by
  obtain ⟨g, hg⟩ := hf.exists_pure
  obtain ⟨it', h⟩ := iterator_find_map_default_yields iI fI g l it f hy hg
  exact ⟨_, it', h⟩

theorem iterator_position_default_total {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (fI : core.ops.function.FnMut F Item Bool)
    (l : List Item) (it : I) (f : F) (hy : Yields iI it l) (hf : TotalOn fI f l)
    (hl : l.length ≤ Usize.max) :
    ∃ r it', core.iter.traits.iterator.Iterator.position.default iI fI it f = ok (r, it') := by
  obtain ⟨g, hg⟩ := hf.exists_pure
  obtain ⟨it', h⟩ := iterator_position_default_yields iI fI g l it f hy hg hl
  exact ⟨_, it', h⟩

/-! ### `iter.map(f).collect::<Vec<_>>()` and friends (the shape the validation code uses) -/

/-- `iter.map(f).collect::<Vec<_>>()` with a pure `f`. -/
theorem collect_map_vec_yields {I O F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item O) (g : Item → O) (l : List Item) (it : I) (f : F)
    (hy : Yields iI it l) (hf : PureOn fI f g l) (hl : l.length ≤ Usize.max) :
    ∃ r, core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator iI fI)
        (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator O) ⟨it, f⟩ = ok r ∧
      (r : Slice O).val = l.map g :=
  collect_vec_yields _ _ _ (yields_map iI fI f g l it hy hf) (by simpa using hl)

/-- `iter.map(f).collect::<Vec<_>>()` with an `f` that only returns: the result has the length of `l`. -/
theorem collect_map_vec_total {I O F Item : Type _} [Nonempty O]
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item O) (l : List Item) (it : I) (f : F)
    (hy : Yields iI it l) (hf : TotalOn fI f l) (hl : l.length ≤ Usize.max) :
    ∃ r, core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator iI fI)
        (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator O) ⟨it, f⟩ = ok r ∧
      (r : Slice O).val.length = l.length := by
  obtain ⟨g, hg⟩ := hf.exists_pure
  obtain ⟨r, hr, hrv⟩ := collect_map_vec_yields iI fI g l it f hy hg hl
  exact ⟨r, hr, by simp [hrv]⟩

/-- `iter.filter_map(f).collect::<Vec<_>>()` with a pure `f`. -/
theorem collect_filterMap_vec_yields {I B F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item (core.option.Option B)) (g : Item → Option B)
    (l : List Item) (it : I) (f : F)
    (hy : Yields iI it l) (hf : PureOn fI f g l) (hl : l.length ≤ Usize.max) :
    ∃ r, core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator iI fI)
        (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator B) ⟨it, f⟩ = ok r ∧
      (r : Slice B).val = l.filterMap g :=
  collect_vec_yields _ _ _ (yields_filterMap iI fI f g l it hy hf)
    (le_trans (List.length_filterMap_le _ _) hl)

/-- `iter.filter(p).collect::<Vec<_>>()` with a pure `p`. -/
theorem collect_filter_vec_yields {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (g : Item → Bool)
    (l : List Item) (it : I) (f : F)
    (hy : Yields iI it l) (hf : PureOn fI f g l) (hl : l.length ≤ Usize.max) :
    ∃ r, core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator iI fI)
        (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator Item) ⟨it, f⟩ = ok r ∧
      (r : Slice Item).val = l.filter g :=
  collect_vec_yields _ _ _ (yields_filter iI fI f g l it hy hf)
    (le_trans (List.length_filter_le _ _) hl)

/-- `v.iter().map(f).collect::<Vec<_>>()` for a vector and a pure `f`: the whole shape in one lemma. -/
theorem vec_iter_map_collect {O F T : Type _}
    (fI : core.ops.function.FnMut F T O) (g : T → O) (v : alloc.vec.Vec T) (f : F)
    (hf : PureOn fI f g (v : Slice T).val) :
    ∃ r, (do
        let s ← alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v
        let it ← core.slice.Slice.iter s
        let m ← core.iter.traits.iterator.Iterator.map.default
          (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) fI it f
        core.iter.traits.iterator.Iterator.collect.default
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) fI)
          (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator O) m) = ok r ∧
      (r : Slice O).val = (v : Slice T).val.map g := by
  obtain ⟨it, hit, hy⟩ := yields_slice_iter (v : Slice T).val (v : Slice T) rfl
  obtain ⟨r, hr, hrv⟩ := collect_map_vec_yields _ fI g _ it f hy hf
    (by have := Slice.length_ineq (v : Slice T); exact this)
  refine ⟨r, ?_, hrv⟩
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_ok, hit, iterator_map_default_eq]
  exact hr

/-- `slice_iter.all(f)` (`MissingStdModels.lean`: the provided `all`). -/
theorem slice_iter_all_yields {T F : Type _} (fI : core.ops.function.FnMut F T Bool)
    (g : T → Bool) (l : List T) (it : core.slice.iter.Iter T) (f : F)
    (hy : Yields (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it l)
    (hf : PureOn fI f g l) :
    ∃ it', core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all fI it f =
      ok (decide (∀ x ∈ l, g x = true), it') :=
  iterator_all_default_yields _ fI g l it f hy hf

end openmls
