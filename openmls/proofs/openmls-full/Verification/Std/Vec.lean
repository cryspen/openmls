/- Spec library: `Vec` / slice items used by `PublicGroup::validate_commit`.

Most `alloc::vec::Vec` and slice specs already exist in TlsCodec's `MissingCoreModelsSpecs`
(`len`, `is_empty`, `new`, `push`, `pop`, `remove`, `as_slice`, `deref`, `extend`, `index`, `get`,
`to_vec`, slice `eq` ...), imported here, so `hax_mvcgen` sees them. This file adds what is
missing: `Vec::eq` (reduced to the slice `eq` spec), `Vec::clone`, `Vec::with_capacity`,
`Vec::append`, `<[T; N]>::as_slice`, and `Vec<u8>` / `[u8]` equality as `decide` of list equality.

`Vec T` and `Slice T` are the same type in the model (`Seq := Slice`), `v.val` is the list. -/
import OpenmlsFull.Assumptions.MissingStdModels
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

/-! ## Equality -/

theorem vec_index_usize_eq {T : Type _} (v : alloc.vec.Vec T) (i : Std.Usize) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i =
      Slice.index_usize v i := by
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index core.Slice.Insts.CoreOpsIndexIndex.index
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_ok]
  simp only [core.Usize.Insts.CoreSliceIndexSliceIndexSliceT, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.index, rust_primitives.slice.slice_index,
    rust_primitives.slice.slice_length]
  by_cases h : i < Slice.len v
  · have hi : i.val < (v : Slice T).val.length := by
      have := Slice.len_val (v : Slice T); scalar_tac
    have hq : (v : Slice T)[i]? = some ((v : Slice T).val[i.val]) := by
      simp [Slice.getElem?_Usize_eq, hi]
    simp [h, Slice.index_usize, hq, hi]
  · have hi : ¬ i.val < (v : Slice T).val.length := by
      intro hh; apply h
      have := Slice.len_val (v : Slice T); scalar_tac
    have hq : (v : Slice T)[i]? = none := by
      simp [Slice.getElem?_Usize_eq, hi]
    simp [h, Slice.index_usize, hq, hi, core.panicking.internal.panic]

theorem vec_eq_loop_eq {T U : Type _} (inst : core.cmp.PartialEq T U) (a : alloc.vec.Vec T)
    (b : alloc.vec.Vec U) (it : core.ops.range.Range Std.Usize) (res : Bool) :
    alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq_loop inst it a b res =
      core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop inst it a b res := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq_loop core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop
  congr 1
  funext p
  obtain ⟨it', res'⟩ := p
  simp only [alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq_loop.body,
    core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop.body, vec_index_usize_eq]
  rfl

theorem vec_eq_eq {T U : Type _} (inst : core.cmp.PartialEq T U) (a : alloc.vec.Vec T)
    (b : alloc.vec.Vec U) :
    alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq inst a b =
      core.Slice.Insts.CoreCmpPartialEqSlice.eq inst a b := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq core.Slice.Insts.CoreCmpPartialEqSlice.eq
  simp only [alloc.vec.Vec.len, core.slice.Slice.len, rust_primitives.sequence.seq_len,
    rust_primitives.slice.slice_length, bind_ok, vec_eq_loop_eq]
  by_cases h : Slice.len a = Slice.len b <;> simp [h]

/-- `Vec<T> == Vec<T>` for an instance that decides `=`. -/
theorem vec_eq_decide {T : Type _} [DecidableEq T] (inst : core.cmp.PartialEq T T)
    (a b : alloc.vec.Vec T)
    (heq : ∀ x y, ⦃ ⌜ True ⌝ ⦄ inst.eq x y ⦃ ⇓ r => ⌜ r = decide (x = y) ⌝ ⦄) :
    alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq inst a b = ok (decide ((a : Slice T).val = (b : Slice T).val)) := by
  rw [vec_eq_eq]
  have := core.Slice.Insts.CoreCmpPartialEqSlice.eq_spec inst a b heq
  obtain ⟨r, hr, hrv⟩ := Aeneas.Std.triple_iff_exists_ok.1 this
  rw [hr, hrv]

/-- `Vec<u8> == Vec<u8>`. -/
@[spec] theorem alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq_u8_spec (a b : alloc.vec.Vec Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq core.U8.Insts.CoreCmpPartialEqU8 a b
    ⦃ ⇓ r => ⌜ r = decide ((a : Slice Std.U8).val = (b : Slice Std.U8).val) ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.2 ⟨_, vec_eq_decide _ a b core.U8.Insts.CoreCmpPartialEqU8.eq_decide_spec, rfl⟩

/-- `[u8] == [u8]`. -/
@[spec] theorem core.Slice.Insts.CoreCmpPartialEqSlice.eq_u8_spec (a b : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ core.Slice.Insts.CoreCmpPartialEqSlice.eq core.U8.Insts.CoreCmpPartialEqU8 a b
    ⦃ ⇓ r => ⌜ r = decide (a.val = b.val) ⌝ ⦄ :=
  core.Slice.Insts.CoreCmpPartialEqSlice.eq_spec _ a b core.U8.Insts.CoreCmpPartialEqU8.eq_decide_spec

/-! ## `Vec::clone` -/

theorem seq_push_ok {T : Type _} (nv : rust_primitives.sequence.Seq T) (x : T)
    (h : (nv : Slice T).val.length < Usize.max) :
    ∃ nv', rust_primitives.sequence.seq_push nv x = ok nv' ∧
      (nv' : Slice T).val = (nv : Slice T).val ++ [x] := by
  have hp := alloc.vec.Vec.push_spec nv x h
  obtain ⟨res', hres', hres'v⟩ := Aeneas.Std.triple_iff_exists_ok.1 hp
  exact ⟨res', by simpa [alloc.vec.Vec.push] using hres', hres'v⟩

theorem vec_clone_loop_yields {T : Type _} (inst : core.clone.Clone T) (g : T → T) :
    ∀ (l : List T) (it : core.slice.iter.Iter T) (nv : rust_primitives.sequence.Seq T),
      Yields (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it l →
      (∀ x ∈ l, inst.clone x = ok (g x)) →
      (nv : Slice T).val.length + l.length ≤ Usize.max →
      ∃ r, alloc.vec.Vec.Insts.CoreCloneClone.clone_loop inst it nv = ok r ∧
        (r : Slice T).val = (nv : Slice T).val ++ l.map g := by
  intro l
  induction l with
  | nil =>
    intro it nv ⟨it', h⟩ _ _
    have h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it =
      ok (none, it') := h
    refine ⟨nv, ?_, by simp⟩
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop
    rw [loop.eq_1]
    simp [alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body, h]
  | cons x xs ih =>
    intro it nv ⟨it', h, hy⟩ hc hl
    have h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it =
      ok (some x, it') := h
    simp only [List.length_cons] at hl
    have hcx := hc x (by simp)
    obtain ⟨nv', hnv', hnv'v⟩ := seq_push_ok nv (g x) (by omega)
    obtain ⟨r, hr, hrv⟩ := ih it' nv' hy (fun y hy' => hc y (List.mem_cons_of_mem _ hy'))
      (by simp [hnv'v]; omega)
    refine ⟨r, ?_, by simp [hrv, hnv'v]⟩
    have hb : alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body inst it nv =
        ok (cont (it', nv')) := by
      simp [alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body, h, hcx, hnv']
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop at hr ⊢
    rw [loop.eq_1]
    simp only [hb, bind_ok]
    exact hr

/-- `Vec::clone` with an element clone that is pure on the elements. -/
theorem vec_clone_yields {T : Type _} (inst : core.clone.Clone T) (g : T → T) (v : alloc.vec.Vec T)
    (h : ∀ x ∈ (v : Slice T).val, inst.clone x = ok (g x)) :
    ∃ r, alloc.vec.Vec.Insts.CoreCloneClone.clone inst v = ok r ∧
      (r : Slice T).val = (v : Slice T).val.map g := by
  obtain ⟨it, hit, hy⟩ := yields_slice_iter (v : Slice T).val (v : Slice T) rfl
  obtain ⟨r, hr, hrv⟩ := vec_clone_loop_yields inst g _ it (Slice.new T) hy h
    (by have := Slice.length_ineq (v : Slice T); simpa using this)
  refine ⟨r, ?_, by simpa using hrv⟩
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone
  simp only [rust_primitives.sequence.seq_empty, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, bind_ok, hit]
  simpa using hr

/-- `Vec<u8>::clone`. -/
@[spec] theorem alloc.vec.Vec.Insts.CoreCloneClone.clone_u8_spec (v : alloc.vec.Vec Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreCloneClone.clone core.U8.Insts.CoreCloneClone v
    ⦃ ⇓ r => ⌜ (r : Slice Std.U8).val = (v : Slice Std.U8).val ⌝ ⦄ := by
  obtain ⟨r, hr, hrv⟩ := vec_clone_yields core.U8.Insts.CoreCloneClone id v (by
    intro x _
    obtain ⟨r, hr, hrv⟩ := Aeneas.Std.triple_iff_exists_ok.1 (core.U8.Insts.CoreCloneClone.clone_spec x)
    simp [hr, hrv])
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, by simpa using hrv⟩

/-! ## `Vec::with_capacity`, `Vec::append`, `<[T; N]>::as_slice` -/

@[spec] theorem alloc.vec.Vec.with_capacity_spec {T : Type _} (c : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.with_capacity T c ⦃ ⇓ r => ⌜ (r : Slice T) = Slice.new T ⌝ ⦄ := by
  have h : alloc.vec.Vec.with_capacity T c = ok (Slice.new T) := by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty]
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, h, rfl⟩

/-- `a.append(&mut b)`: the concatenation (panics only if it exceeds `usize::MAX`); `b` is emptied. -/
@[spec] theorem alloc.vec.Vec.append_spec {T : Type _} (a b : alloc.vec.Vec T)
    (h : (a : Slice T).val.length + (b : Slice T).val.length ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.append a b
    ⦃ ⇓ r => ⌜ (r.1 : Slice T).val = (a : Slice T).val ++ (b : Slice T).val ∧
               (r.2 : Slice T) = Slice.new T ⌝ ⦄ := by
  have hc : ((a : Slice T).val ++ (b : Slice T).val).length ≤ Usize.max := by simpa using h
  have e : alloc.vec.Vec.append a b = ok (Slice.from ((a : Slice T).val ++ (b : Slice T).val) hc, Slice.new T) := by
    simp [alloc.vec.Vec.append, rust_primitives.sequence.seq_concat, rust_primitives.sequence.seq_empty, hc, h]
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, e, by simp, rfl⟩

@[spec] theorem core.array.Array.as_slice_spec {T : Type _} {N : Std.Usize} (a : Std.Array T N) :
    ⦃ ⌜ True ⌝ ⦄ core.array.Array.as_slice a ⦃ ⇓ r => ⌜ r.val = a.val ⌝ ⦄ := by
  have e : core.array.Array.as_slice a = ok (Std.Array.to_slice a) := by
    simp [core.array.Array.as_slice, rust_primitives.slice.array_as_slice]
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, e, by simp [Std.Array.to_slice]⟩

/-! ## `[T]::to_vec`, `Vec::from(&[T])` -/

/-- `s.to_vec()` for `u8`. -/
@[spec] theorem alloc.slice.Slice.to_vec_u8_spec (s : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone s
    ⦃ ⇓ r => ⌜ (r : Slice Std.U8) = s ⌝ ⦄ :=
  alloc.slice.Slice.to_vec_spec _ s core.U8.Insts.CoreCloneClone.clone_spec

/-- `Vec::from(&[T])` is `to_vec` (`MissingStdModels.lean`). -/
theorem vec_from_slice_eq {T : Type _} (inst : core.clone.Clone T) (s : Slice T) :
    alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from inst s = alloc.slice.Slice.to_vec inst s := rfl

/-- `Vec::from(&[T])` with an identity clone (`Copy` types, e.g. `u8`). -/
theorem alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from_spec {T : Type _}
    (inst : core.clone.Clone T) (s : Slice T)
    (hclone : ∀ x, ⦃ ⌜ True ⌝ ⦄ inst.clone x ⦃ ⇓ y => ⌜ y = x ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from inst s
    ⦃ ⇓ r => ⌜ (r : Slice T) = s ⌝ ⦄ :=
  alloc.slice.Slice.to_vec_spec inst s hclone

@[spec] theorem alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from_u8_spec (s : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from core.U8.Insts.CoreCloneClone s
    ⦃ ⇓ r => ⌜ (r : Slice Std.U8) = s ⌝ ⦄ :=
  alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from_spec _ s core.U8.Insts.CoreCloneClone.clone_spec

end openmls
