/- TlsCodec complements: `Vec<T>::tls_serialized_len` panic freedom conditional on the elements.
The TlsCodec lemmas (`alloc.vec.Vec.size_pf`) need the element size to be total for ALL elements
(`Size.Lawful`); here it is only needed for the elements actually in the vector (the hand-written
`Extension::tls_serialized_len` is total only for bounded values). Candidates for TlsCodec.

Not in the `Std.lean` umbrella: it imports TlsCodec's `PanicFreedom` spec set, which only the codec
proofs (`PanicFreedom/CodecSize*.lean`) use. -/
import OpenmlsFull.Assumptions.DepsModels
import OpenmlsFull.Verification.Std.Triple
import TlsCodec.Verification.PanicFreedom
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.deprecated.syntax false
set_option linter.unusedVariables false
namespace openmls
open tls_codec

/-- `Shared0Slice.fold_pf` restricted to the elements satisfying `Q`. -/
theorem Shared0Slice.fold_pf_on {T C : Type _}
    (inst : core.ops.function.FnMut C (Std.Usize × T) Std.Usize) (Q : T → Prop)
    (h : ∀ c a x, Q x → ⦃ ⌜ True ⌝ ⦄ inst.call_mut c (a, x) ⦃ ⇓ _ => ⌜ True ⌝ ⦄)
    (it : core.slice.iter.Iter T) (hQ : ∀ x ∈ (it : Slice T).val, Q x) (acc : Std.Usize) (c : C) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold inst it acc c
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  simp only [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold,
    core.iter.traits.iterator.Iterator.fold.default, core.iter.traits.iterator.iter_fold,
    core.iter.traits.iterator.iter_fold_loop]
  apply Aeneas.Std.WP.spec_to_mvcgen
  apply Aeneas.Std.loop.spec_decr_nat
    (fun p : core.slice.iter.Iter T × C × Std.Usize => (p.1 : Slice T).val.length)
    (fun p => ∀ x ∈ (p.1 : Slice T).val, Q x)
  · rintro ⟨it', c', a⟩ hinv
    simp only [core.iter.traits.iterator.iter_fold_loop.body,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove]
    by_cases hz : Slice.len it' = 0#usize
    · simp [hz]
    · have hpos : 0 < (it' : Slice T).val.length := by
        rcases Nat.eq_zero_or_pos (it' : Slice T).val.length with h0 | h0
        · exfalso; apply hz; apply UScalar.eq_of_val_eq; simp [Slice.len, h0]
        · exact h0
      have hq0 : Q (it' : Slice T).val[0] := hinv _ (List.getElem_mem hpos)
      obtain ⟨⟨a1, f1⟩, hv⟩ := triple_true_ok (h c' a _ hq0)
      simp [hz, hpos, hv]
      intro x hx
      exact hinv x (List.mem_of_mem_tail hx)
  · exact hQ


/-- `<&[T]>::tls_serialized_len` is total when the element size is, for the
elements of the slice only. -/
theorem Shared0Slice.size_pf_on {T : Type _} (SizeInst : Size T) (self_ : Slice T)
    (h : ∀ x ∈ self_.val, ⦃ ⌜ True ⌝ ⦄ SizeInst.tls_serialized_len x ⦃ ⇓ _ => ⌜ True ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ Shared0Slice.Insts.Tls_codecSize.tls_serialized_len SizeInst self_
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hcall : ∀ c a x, (x ∈ self_.val) → ⦃ ⌜ True ⌝ ⦄
      (quic_vec.SizeShared0Slice.tls_serialized_len.closure.Insts.CoreOpsFunctionFnMutPairUsizeShared2TUsize
        SizeInst).call_mut c (a, x) ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
    intro c a x hx
    have hs := h x hx
    mvcgen [quic_vec.SizeShared0Slice.tls_serialized_len.closure.Insts.CoreOpsFunctionFnMutPairUsizeShared2TUsize.call_mut,
      hs]
  have hm := Shared0Slice.size_closure_map_spec SizeInst
  have hit : ⦃ ⌜ True ⌝ ⦄ core.slice.Slice.iter self_ ⦃ ⇓ r => ⌜ r = self_ ⌝ ⦄ := by
    apply triple_iff_exists_ok.mpr
    refine ⟨self_, ?_, rfl⟩
    unfold core.slice.Slice.iter; simp [rust_primitives.sequence.seq_from_slice]
  have hl : ∀ it, it = self_ → ∀ acc c, ⦃ ⌜ True ⌝ ⦄
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
        (quic_vec.SizeShared0Slice.tls_serialized_len.closure.Insts.CoreOpsFunctionFnMutPairUsizeShared2TUsize
          SizeInst) it acc c ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
    rintro it rfl acc c
    exact Shared0Slice.fold_pf_on _ (· ∈ it.val) hcall it (fun x hx => hx) acc c
  mvcgen [Shared0Slice.Insts.Tls_codecSize.tls_serialized_len, hit, hl, hm]
  all_goals
    (simp only [quic_vec.SizeShared0Slice.tls_serialized_len.closure_1.Insts.CoreOpsFunctionFnOnceTupleContentLengthUsize.call_once]
     mvcgen [quic_vec.SizeShared0Slice.tls_serialized_len.closure_1.Insts.CoreOpsFunctionFnOnceTupleContentLengthUsize.call_once]
     intros
     simp only [PostCond.ok]
     mvcgen [len_add_triple])

/-- `Vec<T>::tls_serialized_len`, conditional on the elements. -/
theorem alloc.vec.Vec.size_pf_on {T : Type _} (SizeInst : Size T) (self_ : alloc.vec.Vec T)
    (h : ∀ x ∈ (self_ : Slice T).val, ⦃ ⌜ True ⌝ ⦄ SizeInst.tls_serialized_len x ⦃ ⇓ _ => ⌜ True ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.Tls_codecSize.tls_serialized_len SizeInst self_
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hl : ∀ s : Slice T, s = (self_ : Slice T) → ⦃ ⌜ True ⌝ ⦄
      Shared0Slice.Insts.Tls_codecSize.tls_serialized_len SizeInst s ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
    rintro s rfl; exact Shared0Slice.size_pf_on SizeInst _ h
  mvcgen [alloc.vec.Vec.Insts.Tls_codecSize.tls_serialized_len, alloc.vec.Vec.as_slice, hl]


end openmls
