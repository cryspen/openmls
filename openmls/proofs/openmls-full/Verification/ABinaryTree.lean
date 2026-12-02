/- Proofs of the obligations of `ABinaryTree` (tree.rs). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Assumptions.CoreSpecs
import OpenmlsFull.Verification.HaxLemmas
import TlsCodec.Assumptions.MissingCoreModelsSpecs
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
namespace openmls

theorem abt_U32_size : Aeneas.Std.U32.size = 2^32 := by scalar_tac

theorem abt_lz_le (x : Std.U32) (h : x ≠ 0#u32) :
    (Aeneas.Std.core.num.U32.leading_zeros x).val ≤ 31 := by
  have hx : x.bv ≠ 0 := by
    intro h'; apply h; cases x; subst h'; first | decide | rfl
  simp only [Aeneas.Std.core.num.U32.leading_zeros, BitVec.leadingZeros, hx, ite_false]
  simp only [UScalar.val, UScalarTy.U32_numBits_eq, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
  have := Nat.mod_le (32 - Nat.log 2 x.bv.toNat - 1) (2^32)
  omega

theorem abt_lz_ge (x : Std.U32) (h : x.val < 2^31) (h0 : x ≠ 0#u32) :
    1 ≤ (Aeneas.Std.core.num.U32.leading_zeros x).val := by
  have hx : x.bv ≠ 0 := by
    intro h'; apply h0; cases x; subst h'; first | decide | rfl
  simp only [Aeneas.Std.core.num.U32.leading_zeros, BitVec.leadingZeros, hx, ite_false]
  simp only [UScalar.val, UScalarTy.U32_numBits_eq, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
  have h1 : x.bv.toNat < 2^31 := h
  have hne : x.bv.toNat ≠ 0 := fun e => hx (BitVec.eq_of_toNat_eq (by simpa using e))
  have h2 : Nat.log 2 x.bv.toNat < 31 := (Nat.log_lt_iff_lt_pow (by omega) hne).2 h1
  have h3 : 32 - Nat.log 2 x.bv.toNat - 1 < 2^32 := by omega
  rw [Nat.mod_eq_of_lt h3]
  omega

@[spec]
theorem abt_TreeSize_new (x : Std.U32) (h : x.val < 2^31) :
  ⦃ ⌜ True ⌝ ⦄ binary_tree.array_representation.treemath.TreeSize.new x
  ⦃ ⇓ res => ⌜ res > 0#u32 ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.TreeSize.new
  unfold binary_tree.array_representation.treemath.log2
  simp only [core.num.U32.leading_zeros, rust_primitives.arithmetic.leading_zeros_u32]
  hax_mvcgen
  all_goals (try have := abt_lz_le x (by assumption))
  all_goals (try have := abt_lz_ge x h (by assumption))
  all_goals (try simp_all [Nat.shiftLeft_eq])
  all_goals (try have hU : Aeneas.Std.U32.size = 2^32 := by scalar_tac)
  all_goals (try have hM : 2^32 ≤ Aeneas.Std.UScalar.max Aeneas.Std.UScalarTy.Usize + 1 := by scalar_tac)
  all_goals (try (have hp : ∀ n, 1 ≤ n → n ≤ 31 → 1 < 2 ^ n % 2^32 := by
                    intro n h1 h2
                    rw [Nat.mod_eq_of_lt (by calc 2^n ≤ 2^31 := Nat.pow_le_pow_right (by omega) h2
                                                  _ < 2^32 := by norm_num)]
                    calc 1 < 2^1 := by norm_num
                      _ ≤ 2^n := Nat.pow_le_pow_right (by omega) h1))
  all_goals (try simp_all [hU])
  all_goals (try omega)
  all_goals (try (have := hp (31 - (Aeneas.Std.core.num.U32.leading_zeros x).val + 1) (by omega) (by omega); omega))


@[spec]
theorem abt_TreeSize_u32 (r : binary_tree.array_representation.treemath.TreeSize) :
  ⦃ ⌜ True ⌝ ⦄ binary_tree.array_representation.treemath.TreeSize.u32 r
  ⦃ ⇓ x => ⌜ x = r ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.TreeSize.u32
  hax_mvcgen

@[spec]
theorem binary_tree.array_representation.tree.ABinaryTree.tree_size.spec.proof {L : Type _} {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L) (coredefaultDefaultInst :
  core.default.Default L) (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1) (coredefaultDefaultInst1 :
  core.default.Default P1)
  (self : binary_tree.array_representation.tree.ABinaryTree L P1)
  (corecloneCloneInstLawful : core.clone.Clone.Lawful L corecloneCloneInst)
  (corefmtDebugInstLawful : core.fmt.Debug.Lawful L corefmtDebugInst)
  (coredefaultDefaultInstLawful : core.default.Default.Lawful L
  coredefaultDefaultInst)
  (corecloneCloneInst1Lawful : core.clone.Clone.Lawful P1 corecloneCloneInst1)
  (corefmtDebugInst1Lawful : core.fmt.Debug.Lawful P1 corefmtDebugInst1)
  (coredefaultDefaultInst1Lawful : core.default.Default.Lawful P1
  coredefaultDefaultInst1) :
  binary_tree.array_representation.tree.ABinaryTree.tree_size.spec
  corecloneCloneInst corefmtDebugInst coredefaultDefaultInst
  corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self
  corecloneCloneInstLawful corefmtDebugInstLawful coredefaultDefaultInstLawful
  corecloneCloneInst1Lawful corefmtDebugInst1Lawful
  coredefaultDefaultInst1Lawful := by
  unfold binary_tree.array_representation.tree.ABinaryTree.tree_size.spec
    binary_tree.array_representation.tree.ABinaryTree.tree_size.pre
    binary_tree.array_representation.tree.ABinaryTree.tree_size
  apply RustM.triple_of_pre
  intro hpre
  unfold binary_tree.array_representation.treemath.MAX_TREE_SIZE at *
  hax_mvcgen
  have hU := abt_U32_size
  all_goals (try simp_all [Nat.shiftLeft_eq, hU])
  all_goals (try omega)
  all_goals (try (subst_vars))
  all_goals (try (simp only [decide_eq_true_eq, UScalar.le_equiv] at *))
  all_goals (try scalar_tac)

@[spec]
theorem abt_LeafNodeIndex_usize (i : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄ binary_tree.array_representation.treemath.LeafNodeIndex.usize i
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.usize
    binary_tree.array_representation.treemath.LeafNodeIndex.u32
  hax_mvcgen

@[spec]
theorem abt_slice_get_usize {T : Type _} (s : Slice T) (i : Std.Usize) :
  ⦃ ⌜ True ⌝ ⦄ core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.slice.Slice.get
  hax_mvcgen

@[spec]
theorem abt_unwrap_or {T : Type _} (o : core.option.Option T) (d : T) :
  ⦃ ⌜ True ⌝ ⦄ core.option.Option.unwrap_or o d ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.option.Option.unwrap_or
  cases o <;> hax_mvcgen

@[spec]
theorem
  binary_tree.array_representation.tree.ABinaryTree.leaf_by_index.spec.proof
   {L : Type _} {P1 : Type _} (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L) (coredefaultDefaultInst :
  core.default.Default L) (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1) (coredefaultDefaultInst1 :
  core.default.Default P1)
  (self : binary_tree.array_representation.tree.ABinaryTree L P1)
  (leaf_index : binary_tree.array_representation.treemath.LeafNodeIndex)
  (corecloneCloneInstLawful : core.clone.Clone.Lawful L corecloneCloneInst)
  (corefmtDebugInstLawful : core.fmt.Debug.Lawful L corefmtDebugInst)
  (coredefaultDefaultInstLawful : core.default.Default.Lawful L
  coredefaultDefaultInst)
  (corecloneCloneInst1Lawful : core.clone.Clone.Lawful P1 corecloneCloneInst1)
  (corefmtDebugInst1Lawful : core.fmt.Debug.Lawful P1 corefmtDebugInst1)
  (coredefaultDefaultInst1Lawful : core.default.Default.Lawful P1
  coredefaultDefaultInst1) :
  binary_tree.array_representation.tree.ABinaryTree.leaf_by_index.spec
  corecloneCloneInst corefmtDebugInst coredefaultDefaultInst
  corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self leaf_index
  corecloneCloneInstLawful corefmtDebugInstLawful coredefaultDefaultInstLawful
  corecloneCloneInst1Lawful corefmtDebugInst1Lawful
  coredefaultDefaultInst1Lawful
  := by
  unfold binary_tree.array_representation.tree.ABinaryTree.leaf_by_index.spec
    binary_tree.array_representation.tree.ABinaryTree.leaf_by_index
  hax_mvcgen

@[spec]
theorem abt_into_iter_next {T : Type _} (self : alloc.vec.into_iter.IntoIter T) :
  ⦃ ⌜ True ⌝ ⦄ alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next self
  ⦃ ⇓ r => ⌜ r.1 = (match (self : Slice T).val with
                    | [] => core.option.Option.None
                    | x :: _ => core.option.Option.Some x) ∧
             (r.2 : Slice T).val = (self : Slice T).val.tail ⌝ ⦄ := by
  unfold alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  simp only [rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove]
  by_cases hz : (self : Slice T).val = []
  · have h0 : Slice.len self = 0#usize := by
      apply UScalar.eq_of_val_eq; simp [hz]
    simp [h0, hz]
    hax_mvcgen
  · have hpos : 0 < (self : Slice T).val.length := by
      rcases h : (self : Slice T).val with _ | ⟨a, l⟩
      · exact absurd h hz
      · simp
    have h0 : ¬ (Slice.len self = 0#usize) := by
      intro h; have h2 : (Slice.len self).val = (self : Slice T).val.length := by simp
      have h3 : (self : Slice T).val.length = 0 := by rw [← h2, h]; rfl
      omega
    simp [h0, hpos]
    hax_mvcgen
    obtain ⟨a, l, hl⟩ : ∃ a l, (self : Slice T).val = a :: l := List.exists_cons_of_ne_nil hz
    refine ⟨?_, ?_⟩
    · simp [hl]
    · exact Slice.from_val _ _

@[spec]
theorem abt_enum_next {T : Type _}
    (self : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter T))
    (h : self.count.val + ((self.iter : Slice T).val.length) ≤ Usize.max) :
  ⦃ ⌜ True ⌝ ⦄
  core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
    (alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T) self
  ⦃ ⇓ r => ⌜ (match (self.iter : Slice T).val with
              | [] => r.1 = core.option.Option.None ∧ r.2.count = self.count
              | x :: _ => r.1 = core.option.Option.Some (self.count, x) ∧
                          r.2.count.val = self.count.val + 1) ∧
             (r.2.iter : Slice T).val = (self.iter : Slice T).val.tail ⌝ ⦄ := by
  unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
  hax_mvcgen
  all_goals (rcases hl : (self.iter : Slice T).val with _ | ⟨a, l⟩ <;> simp_all <;> (try scalar_tac))


@[spec]
theorem abt_vec_into_iter {T : Type _} (self : alloc.vec.Vec T) :
  ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter self
  ⦃ ⇓ r => ⌜ (r : Slice T) = (self : Slice T) ⌝ ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  hax_mvcgen

@[spec]
theorem abt_enumerate_default {S T : Type _} (inst : core.iter.traits.iterator.Iterator S T) (self : S) :
  ⦃ ⌜ True ⌝ ⦄ core.iter.traits.iterator.Iterator.enumerate.default inst self
  ⦃ ⇓ r => ⌜ r.iter = self ∧ r.count = 0#usize ⌝ ⦄ := by
  unfold core.iter.traits.iterator.Iterator.enumerate.default
    core.iter.adapters.enumerate.Enumerate.new
  hax_mvcgen

@[spec]
theorem abt_default_spec {L : Type _} (inst : core.default.Default L)
    (h : core.default.Default.Lawful L inst) :
    ⦃ ⌜ True ⌝ ⦄ inst.default ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := h.default_spec

@[spec]
theorem abt_new_loop_spec {L : Type _} {P1 : Type _}
    (coredefaultDefaultInst : core.default.Default L)
    (coredefaultDefaultInst1 : core.default.Default P1)
    (hD : core.default.Default.Lawful L coredefaultDefaultInst)
    (hD1 : core.default.Default.Lawful P1 coredefaultDefaultInst1)
    (iter : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter
      (binary_tree.array_representation.tree.TreeNode L P1)))
    (leaf_nodes : alloc.vec.Vec L) (parent_nodes : alloc.vec.Vec P1)
    (h1 : iter.count.val + (iter.iter : Slice _).val.length ≤ 2^30)
    (h2 : (leaf_nodes : Slice L).val.length + (parent_nodes : Slice P1).val.length ≤ iter.count.val) :
    ⦃ ⌜ True ⌝ ⦄
    binary_tree.array_representation.tree.ABinaryTree.new_loop coredefaultDefaultInst
      coredefaultDefaultInst1 iter leaf_nodes parent_nodes
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.tree.ABinaryTree.new_loop
  apply loop_spec
    (fun x => x.1.count.val + (x.1.iter : Slice _).val.length ≤ 2^30 ∧
      (x.2.1 : Slice L).val.length + (x.2.2 : Slice P1).val.length ≤ x.1.count.val)
    (· < ·) (fun x => (x.1.iter : Slice _).val.length) wellFounded_lt
  · exact ⟨h1, h2⟩
  · rintro ⟨it, l, p⟩ ⟨hi1, hi2⟩
    simp only at hi1 hi2
    unfold binary_tree.array_representation.tree.ABinaryTree.new_loop.body
    hax_mvcgen
    all_goals (try assumption)
    all_goals (rcases hl : (it.iter : Slice _).val with _ | ⟨a, l'⟩ <;> simp_all <;> (try scalar_tac))

@[spec]
theorem
  binary_tree.array_representation.tree.ABinaryTree.new.spec.proof {L : Type _}
                                                                  {P1 : Type _}
                                                                  (corecloneCloneInst
                                                                  :
                                                                  core.clone.Clone
                                                                  L)
                                                                  (corefmtDebugInst
                                                                  :
                                                                  core.fmt.Debug
                                                                  L)
                                                                  (coredefaultDefaultInst
                                                                  :
                                                                  core.default.Default
                                                                  L)
                                                                  (corecloneCloneInst1
                                                                  :
                                                                  core.clone.Clone
                                                                  P1)
                                                                  (corefmtDebugInst1
                                                                  :
                                                                  core.fmt.Debug
                                                                  P1)
                                                                  (coredefaultDefaultInst1
                                                                  :
                                                                  core.default.Default
                                                                  P1)
  (nodes : alloc.vec.Vec (binary_tree.array_representation.tree.TreeNode L P1))
  (corecloneCloneInstLawful : core.clone.Clone.Lawful L corecloneCloneInst)
  (corefmtDebugInstLawful : core.fmt.Debug.Lawful L corefmtDebugInst)
  (coredefaultDefaultInstLawful : core.default.Default.Lawful L
  coredefaultDefaultInst)
  (corecloneCloneInst1Lawful : core.clone.Clone.Lawful P1 corecloneCloneInst1)
  (corefmtDebugInst1Lawful : core.fmt.Debug.Lawful P1 corefmtDebugInst1)
  (coredefaultDefaultInst1Lawful : core.default.Default.Lawful P1
  coredefaultDefaultInst1) :
  binary_tree.array_representation.tree.ABinaryTree.new.spec corecloneCloneInst
  corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1
  coredefaultDefaultInst1 nodes corecloneCloneInstLawful corefmtDebugInstLawful
  coredefaultDefaultInstLawful corecloneCloneInst1Lawful
  corefmtDebugInst1Lawful coredefaultDefaultInst1Lawful
  := by
  unfold binary_tree.array_representation.tree.ABinaryTree.new.spec
    binary_tree.array_representation.tree.ABinaryTree.new
  unfold binary_tree.array_representation.treemath.MAX_TREE_SIZE
  hax_mvcgen
  case vc2 => exact coredefaultDefaultInstLawful
  case vc3 => exact coredefaultDefaultInst1Lawful
  have hU := abt_U32_size
  all_goals (try simp_all [Nat.shiftLeft_eq, abt_U32_size])
  case vc4 => omega

@[spec]
theorem
  binary_tree.array_representation.tree.ABinaryTree.from_components.spec.proof
   {L : Type _} {P1 : Type _} (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L) (coredefaultDefaultInst :
  core.default.Default L) (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1) (coredefaultDefaultInst1 :
  core.default.Default P1) (leaf_nodes : alloc.vec.Vec L)
  (parent_nodes : alloc.vec.Vec P1)
  (corecloneCloneInstLawful : core.clone.Clone.Lawful L corecloneCloneInst)
  (corefmtDebugInstLawful : core.fmt.Debug.Lawful L corefmtDebugInst)
  (coredefaultDefaultInstLawful : core.default.Default.Lawful L
  coredefaultDefaultInst)
  (corecloneCloneInst1Lawful : core.clone.Clone.Lawful P1 corecloneCloneInst1)
  (corefmtDebugInst1Lawful : core.fmt.Debug.Lawful P1 corefmtDebugInst1)
  (coredefaultDefaultInst1Lawful : core.default.Default.Lawful P1
  coredefaultDefaultInst1) :
  binary_tree.array_representation.tree.ABinaryTree.from_components.spec
  corecloneCloneInst corefmtDebugInst coredefaultDefaultInst
  corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 leaf_nodes
  parent_nodes corecloneCloneInstLawful corefmtDebugInstLawful
  coredefaultDefaultInstLawful corecloneCloneInst1Lawful
  corefmtDebugInst1Lawful coredefaultDefaultInst1Lawful
  := by
  unfold binary_tree.array_representation.tree.ABinaryTree.from_components.spec
    binary_tree.array_representation.tree.ABinaryTree.from_components
  unfold binary_tree.array_representation.treemath.MAX_TREE_SIZE
  hax_mvcgen
  all_goals (try simp_all [Nat.shiftLeft_eq, abt_U32_size])
  · -- `parent_nodes.len() + 1` overflow: excluded by `leaf + parent ≤ 2^30 - 1`
    scalar_tac
  · -- BLOCKER (obligation FALSE in the model): `leaf_nodes.len() + parent_nodes.len()` overflows
    -- when both Vecs have length > Usize.max / 2. `Vec T = Slice T` only bounds each length by
    -- `Usize.max`, and the spec has no precondition. Counterexample: L = P1 = Unit, both
    -- vecs of length 2^(numBits-1).
    sorry



end openmls
