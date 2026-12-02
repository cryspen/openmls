/- Proofs of the treemath obligations of the functions with loops. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Assumptions.CoreSpecs
import OpenmlsFull.Verification.HaxLemmas
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.ambiguousOpen false
namespace openmls
open binary_tree.array_representation.treemath

theorem loops_lca_loop0_spec (x0 y0 : Std.U32) (hx : x0.val < 2^30) (hy : y0.val < 2^30)
    (hxe : x0.val % 2 = 0) (hye : y0.val % 2 = 0) (hne : x0 ≠ y0)
    (xn yn : Std.U32) (k : Std.I32) (j : Nat) (hk : k.val = j) (hj : j ≤ 30)
    (hxn : xn.val = x0.val / (2:Nat)^j) (hyn : yn.val = y0.val / (2:Nat)^j) :
    ⦃ ⌜ True ⌝ ⦄ lowest_common_ancestor_loop0 xn yn k
    ⦃ ⇓ r => ⌜ ∃ j : Nat, 2 ≤ j ∧ j ≤ 30 ∧ r.2.val = j ∧ r.1.val = x0.val / (2:Nat)^j ⌝ ⦄ := by
  unfold lowest_common_ancestor_loop0
  apply loop_spec
    (inv := fun s : Std.U32 × Std.U32 × Std.I32 => ∃ j : Nat, s.2.2.val = j ∧ j ≤ 30 ∧
      s.1.val = x0.val / (2:Nat)^j ∧ s.2.1.val = y0.val / (2:Nat)^j)
    (rel := (· < ·)) (termination := fun s => s.1.val + s.2.1.val) wellFounded_lt
  · exact ⟨j, hk, hj, hxn, hyn⟩
  · rintro ⟨xn, yn, k⟩ ⟨j, hk, hj, hxn, hyn⟩
    simp only [lowest_common_ancestor_loop0.body]
    hax_mvcgen
    · -- continue: invariant + measure
      have hb := ‹(xn != yn) = true›
      have hne' : xn.val ≠ yn.val := by
        intro h; apply (bne_iff_ne).1 hb; exact UScalar.eq_of_val_eq h
      have hlt : j < 30 := by
        by_contra hc
        apply hne'
        have h1 : x0.val / 2^j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
        have h2 : y0.val / 2^j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
        omega
      rename_i r1 a1 a2 a3 r2 b1 b2 b3 r3 c1
      have e1 : r1.val = x0.val / 2^(j+1) := by
        rw [a1, hxn, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ]; rfl
      have e2 : r2.val = y0.val / 2^(j+1) := by
        rw [b1, hyn, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ]; rfl
      refine ⟨⟨j+1, ?_, by omega, e1, e2⟩, Or.inl ?_⟩
      · scalar_tac
      · have : r1.val = xn.val / 2 := by rw [a1, Nat.shiftRight_eq_div_pow]; rfl
        have : r2.val = yn.val / 2 := by rw [b1, Nat.shiftRight_eq_div_pow]; rfl
        omega
    · exfalso; scalar_tac
    · exfalso; scalar_tac
    · -- done
      have hb : ¬ (xn != yn) = true := ‹¬ (xn != yn) = true›
      have heq : xn.val = yn.val := by simpa using hb
      refine ⟨j, ?_, hj, hk, hxn⟩
      by_contra hc
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> (apply hne; apply UScalar.eq_of_val_eq; simp at hxn hyn <;> omega)

@[spec] theorem loops_MAX_TREE_SIZE :
    ⦃ ⌜ True ⌝ ⦄ MAX_TREE_SIZE ⦃ ⇓ r => ⌜ r.val = 2^30 - 1 ⌝ ⦄ := by
  unfold MAX_TREE_SIZE
  hax_mvcgen <;> simp_all [U32.size, U32.numBits]

@[spec] theorem loops_MAX_LEAF :
    ⦃ ⌜ True ⌝ ⦄ MAX_LEAF ⦃ ⇓ r => ⌜ r.val = 2^29 - 1 ⌝ ⦄ := by
  unfold MAX_LEAF MAX_TREE_INDEX
  hax_mvcgen [loops_MAX_TREE_SIZE] <;> simp_all [U32.size, U32.numBits]


/-- trailing ones of a natural number. -/
def loops_lv (n : Nat) : Nat :=
  if h : n % 2 = 1 then loops_lv (n / 2) + 1 else 0
termination_by n
decreasing_by omega

theorem loops_lv_odd (n : Nat) (h : n % 2 = 1) : loops_lv n = loops_lv (n / 2) + 1 := by
  rw [loops_lv]; simp [h]

theorem loops_lv_even (n : Nat) (h : n % 2 = 0) : loops_lv n = 0 := by
  rw [loops_lv]; simp [h]

theorem loops_lv_char : ∀ (r n : Nat), r < 32 → (∀ i < r, n.testBit i = true) →
    n.testBit r = false → loops_lv n = r := by
  intro r
  induction r with
  | zero =>
    intro n _ _ h0
    apply loops_lv_even
    simp [Nat.testBit_zero] at h0; omega
  | succ r ih =>
    intro n hr h1 h2
    have h0 := h1 0 (by omega)
    simp [Nat.testBit_zero] at h0
    rw [loops_lv_odd n (by omega)]
    have := ih (n / 2) (by omega) (fun i hi => by
      have := h1 (i+1) (by omega); rwa [Nat.testBit_succ] at this)
      (by rw [← Nat.testBit_succ]; exact h2)
    omega

theorem loops_lv_ge : ∀ (r n : Nat), (∀ i < r, n.testBit i = true) → r ≤ loops_lv n := by
  intro r
  induction r with
  | zero => intro n _; omega
  | succ r ih =>
    intro n h1
    have h0 := h1 0 (by omega)
    simp [Nat.testBit_zero] at h0
    rw [loops_lv_odd n (by omega)]
    have := ih (n / 2) (fun i hi => by
      have := h1 (i+1) (by omega); rwa [Nat.testBit_succ] at this)
    omega

theorem loops_allones : ∀ (j x : Nat), (∀ i < j, x.testBit i = true) → 2^j - 1 ≤ x := by
  intro j
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x h1
    have h0 := h1 0 (by omega)
    simp [Nat.testBit_zero] at h0
    have := ih (x / 2) (fun i hi => by
      have := h1 (i+1) (by omega); rwa [Nat.testBit_succ] at this)
    have : 2^(j+1) = 2 * 2^j := by ring
    omega

theorem loops_bits_ge (x j i : Nat) (hx : x < 2^j) (hi : j ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))

theorem loops_parent_bits (x k i : Nat) (hxk : ∀ j < k, x.testBit j = true) (hk0 : x.testBit k = false) :
    ((x ||| (1 <<< k)) ^^^ (((x >>> (k+1)) &&& 1) <<< (k+1))).testBit i =
      (decide (i < k) || decide (i = k) || (!decide (i = k+1) && x.testBit i)) := by
  have h1 : ∀ j, Nat.testBit 1 j = decide (j = 0) := by
    intro j; rw [Bool.eq_iff_iff]; simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, h1]
  rcases Nat.lt_trichotomy i k with h | h | h
  · have := hxk i h
    simp [this, h, show ¬ k + 1 ≤ i by omega]
  · subst h; simp [hk0]
  · by_cases h2 : i = k + 1
    · subst h2; simp
    · have : i - (k+1) ≠ 0 := by omega
      have e : k + 1 + (i - (k + 1)) = i := by omega
      simp [this, e, show ¬ i < k by omega, show ¬ i = k by omega, h2, show k + 1 ≤ i by omega, show k ≤ i by omega, show i - k ≠ 0 by omega]

/-- The pure mathematical content of one `parent` step in a full tree of `2^m - 1` nodes. -/
theorem loops_parent_step (m x k : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 30) (hx : x < 2^m - 1)
    (hne : x ≠ 2^(m-1) - 1) (hk : k ≤ 32) (hxk : ∀ i < k, x.testBit i = true)
    (hk0 : k < 32 → x.testBit k = false) :
    k + 2 ≤ m ∧ loops_lv x = k ∧
    ∃ p, p = ((x ||| (1 <<< k)) ^^^ (((x >>> (k+1)) &&& 1) <<< (k+1))) ∧
      p % 2 = 1 ∧ p < 2^m - 1 ∧ k + 1 ≤ loops_lv p := by
  have hpm : 2^m = 2 * 2^(m-1) := by
    rw [← pow_succ']; congr 1; omega
  have hx2 : x < 2^m := by omega
  have hkm : k < m := by
    by_contra hc
    have := loops_allones m x (fun i hi => hxk i (by omega))
    omega
  have hk32 : k < 32 := by omega
  have hk0' := hk0 hk32
  have hkm2 : k + 2 ≤ m := by
    by_contra hc
    have hk' : k = m - 1 := by omega
    have h1 := loops_allones k x hxk
    have h2 : x < 2^k := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      by_cases hik : i = k
      · subst hik; exact hk0'
      · exact loops_bits_ge x m i hx2 (by omega)
    apply hne
    rw [← hk']; omega
  refine ⟨hkm2, loops_lv_char k x hk32 hxk hk0', _, rfl, ?_, ?_, ?_⟩
  · have := loops_parent_bits x k 0 hxk hk0'
    rw [Nat.testBit_zero] at this
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simpa using this
    · simpa [h] using this
  · have hlt : ((x ||| (1 <<< k)) ^^^ (((x >>> (k+1)) &&& 1) <<< (k+1))) < 2^m := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [loops_parent_bits x k i hxk hk0']
      have := loops_bits_ge x m i hx2 hi
      simp [this]; omega
    have hne2 : ((x ||| (1 <<< k)) ^^^ (((x >>> (k+1)) &&& 1) <<< (k+1))) ≠ 2^m - 1 := by
      intro h
      have := loops_parent_bits x k (k+1) hxk hk0'
      rw [h, Nat.testBit_two_pow_sub_one] at this
      simp [show k + 1 < m by omega] at this
    omega
  · apply loops_lv_ge
    intro i hi
    rw [loops_parent_bits x k i hxk hk0']
    simp; omega


theorem loops_pow_of_and : ∀ (x : Nat), x &&& (x+1) = 0 → ∃ m, x + 1 = 2^m := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h
    have hb : ∀ i, ¬ (x.testBit i = true ∧ (x+1).testBit i = true) := by
      intro i hi
      have := congrArg (fun n => n.testBit i) h
      simp [Nat.testBit_and, hi.1, hi.2] at this
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    by_cases hodd : x % 2 = 1
    · have hy : (x / 2) &&& (x / 2 + 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        have := hb (i+1)
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        have e : (x + 1) / 2 = x / 2 + 1 := by omega
        rw [e] at this
        simp only [Nat.testBit_and, Nat.zero_testBit]
        by_contra hc
        apply this
        simpa using hc
      obtain ⟨m, hm⟩ := ih (x / 2) (by omega) hy
      exact ⟨m + 1, by rw [pow_succ]; omega⟩
    · exfalso
      have hy0 : x / 2 ≠ 0 := by omega
      have hlog := Nat.testBit_log2 hy0
      apply hb (Nat.log2 (x / 2) + 1)
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have e : (x + 1) / 2 = x / 2 := by omega
      rw [e]
      exact ⟨hlog, hlog⟩

theorem loops_lz (x : Std.U32) (h : x.val ≠ 0) :
    (Aeneas.Std.core.num.U32.leading_zeros x).val = 31 - Nat.log 2 x.val ∧ Nat.log 2 x.val < 32 := by
  have hx : x.bv ≠ 0 := by
    intro h'; apply h; cases x; subst h'; first | decide | simp | rfl
  have hlt : Nat.log 2 x.val < 32 := by
    apply Nat.log_lt_of_lt_pow h
    have := x.bv.isLt
    simpa using this
  refine ⟨?_, hlt⟩
  simp only [Aeneas.Std.core.num.U32.leading_zeros, BitVec.leadingZeros, hx, ite_false]
  simp only [UScalar.val, UScalarTy.U32_numBits_eq, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
  change (32 - Nat.log 2 x.val - 1) % 2 ^ 32 = 31 - Nat.log 2 x.val
  generalize Nat.log 2 x.val = L at *
  omega

@[spec] theorem loops_log2_spec (x : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄ log2 x ⦃ ⇓ r => ⌜ x.val ≠ 0 → r.val = Nat.log 2 x.val ⌝ ⦄ := by
  unfold log2
  simp only [core.num.U32.leading_zeros, rust_primitives.arithmetic.leading_zeros_u32]
  hax_mvcgen
  all_goals (try simp_all)
  all_goals (try have := loops_lz x (by assumption))
  all_goals (try omega)

@[spec] theorem loops_is_multiple_of (n m : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U32.is_multiple_of n m
    ⦃ ⇓ r => ⌜ m.val ≠ 0 → (r = true ↔ n.val % m.val = 0) ⌝ ⦄ := by
  unfold core.num.U32.is_multiple_of
  hax_mvcgen <;> simp_all [UScalar.eq_equiv] <;> omega

def loops_tni : TreeNodeIndex → Nat
  | .Leaf l => 2 * l.val
  | .Parent p => 2 * p.val + 1

@[spec] theorem loops_Parent_from_tree_index (n : Std.U32) :
    ⦃ ⌜ 0 < n.val ∧ n.val % 2 = 1 ⌝ ⦄ ParentNodeIndex.from_tree_index n
    ⦃ ⇓ r => ⌜ r.val = (n.val - 1) / 2 ⌝ ⦄ := by
  unfold ParentNodeIndex.from_tree_index
  hax_mvcgen <;> simp_all <;> omega

@[spec] theorem loops_Leaf_from_tree_index (n : Std.U32) :
    ⦃ ⌜ n.val % 2 = 0 ⌝ ⦄ LeafNodeIndex.from_tree_index n
    ⦃ ⇓ r => ⌜ r.val = n.val / 2 ⌝ ⦄ := by
  unfold LeafNodeIndex.from_tree_index
  hax_mvcgen [loops_is_multiple_of] <;> simp_all <;> omega

@[spec] theorem loops_TNI_new (n : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄ TreeNodeIndex.new n ⦃ ⇓ r => ⌜ loops_tni r = n.val ⌝ ⦄ := by
  unfold TreeNodeIndex.new
  hax_mvcgen [loops_is_multiple_of] <;> simp_all [loops_tni] <;> omega

@[spec] theorem loops_TNI_u32 (t : TreeNodeIndex) :
    ⦃ ⌜ loops_tni t < 2^32 ⌝ ⦄ TreeNodeIndex.u32 t ⦃ ⇓ r => ⌜ r.val = loops_tni t ⌝ ⦄ := by
  unfold TreeNodeIndex.u32
  cases t <;>
  simp only [LeafNodeIndex.to_tree_index, ParentNodeIndex.to_tree_index] <;>
  hax_mvcgen <;> simp_all [loops_tni] <;> scalar_tac

theorem loops_cast_usize (r : Std.U32) : (UScalar.cast .Usize r).val = r.val := by
  simp [UScalar.cast_val_eq]; cases System.Platform.numBits_eq <;> simp [*] <;> scalar_tac

@[spec] theorem loops_level_spec (x : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄ level x ⦃ ⇓ r => ⌜ r.val ≤ 32 ∧ (∀ i < r.val, x.val.testBit i) ∧
      (r.val < 32 → x.val.testBit r.val = false) ∧ (x.val % 2 = 0 → r.val = 0) ⌝ ⦄ := by
  unfold level
  obtain ⟨r, hr, h1, h2, h3⟩ := core.num.U32.trailing_ones.spec x
  rw [hr]
  hax_mvcgen
  simp only [loops_cast_usize]
  refine ⟨h1, h2, h3, fun he => ?_⟩
  by_contra hc
  have := h2 0 (by omega)
  simp [Nat.testBit_zero] at this
  omega

@[spec] theorem loops_LeafNodeIndex_valid (x : LeafNodeIndex) :
    ⦃ ⌜ True ⌝ ⦄ LeafNodeIndex.valid x ⦃ ⇓ r => ⌜ r = true ↔ x.val ≤ 2^29 - 1 ⌝ ⦄ := by
  unfold LeafNodeIndex.valid
  hax_mvcgen [loops_MAX_LEAF]
  simp_all

@[spec] theorem loops_Leaf_to_tree_index (x : LeafNodeIndex) :
    ⦃ ⌜ x.val < 2^31 ⌝ ⦄ LeafNodeIndex.to_tree_index x ⦃ ⇓ r => ⌜ r.val = 2 * x.val ⌝ ⦄ := by
  unfold LeafNodeIndex.to_tree_index
  hax_mvcgen <;> simp_all <;> scalar_tac

theorem loops_lca_loop1_eq : lowest_common_ancestor_loop1 = lowest_common_ancestor_loop0 := rfl
theorem loops_lca_loop2_eq : lowest_common_ancestor_loop2 = lowest_common_ancestor_loop0 := rfl
theorem loops_lca_loop3_eq : lowest_common_ancestor_loop3 = lowest_common_ancestor_loop0 := rfl

theorem loops_tail_arith (xn X j : Nat) (hxn : xn = X / 2^j) (_hX : X < 2^30) (hj2 : 2 ≤ j)
    (hj30 : j ≤ 30) :
    xn * 2^j ≤ X ∧ (xn * 2^j) % 2 = 0 ∧ 2 ≤ 2^(j-1) ∧ 2^(j-1) ≤ 2^29 ∧
      2^(j-1) % 2 = 0 := by
  subst hxn
  refine ⟨Nat.div_mul_le_self _ _, ?_, ?_, Nat.pow_le_pow_right (by omega) (by omega), ?_⟩
  · apply Nat.mod_eq_zero_of_dvd
    exact Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _
  · calc 2 = 2^1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · apply Nat.mod_eq_zero_of_dvd
    exact dvd_pow_self 2 (by omega)

@[spec] theorem loops_lca_loop0_init (x0 y0 : Std.U32) :
    ⦃ ⌜ x0.val < 2^30 ∧ y0.val < 2^30 ∧ x0.val % 2 = 0 ∧ y0.val % 2 = 0 ∧ x0 ≠ y0 ⌝ ⦄
    lowest_common_ancestor_loop0 x0 y0 0#i32
    ⦃ ⇓ r => ⌜ ∃ j : Nat, 2 ≤ j ∧ j ≤ 30 ∧ r.2.val = j ∧ r.1.val = x0.val / (2:Nat)^j ⌝ ⦄ := by
  intro h
  have := loops_lca_loop0_spec x0 y0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x0 y0 0#i32 0
    (by simp) (by omega) (by simp) (by simp)
  exact this trivial

theorem loops_lca_proof
   (x : LeafNodeIndex) (y : LeafNodeIndex) :
  lowest_common_ancestor.spec x y := by
  unfold lowest_common_ancestor.spec lowest_common_ancestor.pre lowest_common_ancestor.post lowest_common_ancestor
  apply RustM.triple_of_pre
  intro hpre
  simp only [loops_lca_loop1_eq, loops_lca_loop2_eq, loops_lca_loop3_eq]
  hax_mvcgen
  all_goals (try simp_all [Nat.shiftRight_eq_div_pow, UScalar.eq_equiv])
  all_goals (try omega)
  all_goals (try (
    obtain ⟨j, hj2, hj30, hk, hxn⟩ := ‹∃ j : Nat, _›
    obtain ⟨t1, t2, t3, t4, t5⟩ := loops_tail_arith _ _ j hxn (by omega) hj2 hj30
    simp only [hk, hxn, Int.toNat_natCast, Nat.shiftLeft_eq, U32.size, U32.numBits,
      UScalarTy.U32_numBits_eq, U32.max, UScalar.max, I32.min, I32.max, IScalar.min, IScalar.max] at *
    generalize ↑_ / 2 ^ j * 2 ^ j = A at *
    generalize 2 ^ (j - 1) = B at *
    omega))
  all_goals (try (exfalso; scalar_tac))
  all_goals (try (
    obtain ⟨j, hj2, hj30, hk, hxn⟩ := ‹∃ j : Nat, _›
    exfalso; scalar_tac))

@[spec] theorem loops_Parent_to_tree_index (p : ParentNodeIndex) :
    ⦃ ⌜ p.val < 2^31 - 1 ⌝ ⦄ ParentNodeIndex.to_tree_index p ⦃ ⇓ r => ⌜ r.val = 2 * p.val + 1 ⌝ ⦄ := by
  unfold ParentNodeIndex.to_tree_index
  hax_mvcgen <;> simp_all <;> scalar_tac

@[spec] theorem loops_Vec_push {T : Type} (v : alloc.vec.Vec T) (x : T) :
    ⦃ ⌜ v.val.length < Usize.max ⌝ ⦄ alloc.vec.Vec.push v x ⦃ ⇓ v1 => ⌜ v1.val = v.val ++ [x] ⌝ ⦄ := by
  intro hlen
  have hlen' : v.val.length < Usize.max := hlen
  have hle : (v.val ++ [x]).length ≤ Usize.max := by simp; omega
  have : alloc.vec.Vec.push v x = ok (Slice.from (v.val ++ [x]) hle) := by
    simp [alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hlen']
    rfl
  rw [this]
  exact RustM.ok_spec (a := (Slice.from (v.val ++ [x]) hle : alloc.vec.Vec T)) (Q := ⇓ (v1 : alloc.vec.Vec T) => ⌜ v1.val = v.val ++ [x] ⌝) (by simp [PostCond.ok]) trivial

theorem loops_k_le (x k : Nat) (hx : x < 2^30) (hxk : ∀ i < k, x.testBit i = true) : k ≤ 30 := by
  by_contra hc
  have := loops_allones 31 x (fun i hi => hxk i (by omega))
  norm_num at this
  omega

theorem loops_lv_lt : ∀ (j n : Nat), n < 2^j - 1 → loops_lv n < j := by
  intro j
  induction j with
  | zero => intro n h; simp at h
  | succ j ih =>
    intro n h
    by_cases hn : n % 2 = 1
    · rw [loops_lv_odd n hn]
      have hp : 2^(j+1) = 2 * 2^j := by ring
      have := ih (n / 2) (by omega)
      omega
    · rw [loops_lv_even n (by omega)]; omega

/-- The index computed by `parent` from the tree index `x` of level `k`. -/
def loops_pidx (x k : Nat) : Nat := (x ||| (1 <<< k)) ^^^ (((x >>> (k+1)) &&& 1) <<< (k+1))

theorem loops_parent_step_nom (x k : Nat) (hk1 : k + 1 < 32) (hxk : ∀ i < k, x.testBit i = true)
    (hk0 : k < 32 → x.testBit k = false) :
    loops_lv x = k ∧ loops_pidx x k % 2 = 1 ∧ k + 1 ≤ loops_lv (loops_pidx x k) := by
  have hk0' := hk0 (by omega)
  refine ⟨loops_lv_char k x (by omega) hxk hk0', ?_, ?_⟩
  · have := loops_parent_bits x k 0 hxk hk0'
    rw [Nat.testBit_zero] at this
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simpa [loops_pidx] using this
    · simpa [loops_pidx, h] using this
  · apply loops_lv_ge
    intro i hi
    unfold loops_pidx
    rw [loops_parent_bits x k i hxk hk0']
    simp; omega

theorem loops_idx_eq (x k : Nat) (hk : k + 1 < 32) :
    ((x ||| (1 <<< k) % U32.size) ^^^ (((x >>> (k+1)) &&& 1) <<< (k+1)) % U32.size) =
      loops_pidx x k := by
  have h1 : 1 <<< k < U32.size := by
    simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega : k < 32)
  have h2 : ((x >>> (k+1)) &&& 1) <<< (k+1) < U32.size := by
    simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq]
    have : ((x >>> (k+1)) &&& 1) ≤ 1 := by
      rw [Nat.and_one_is_mod]; omega
    rw [Nat.shiftLeft_eq]
    calc _ ≤ 1 * 2^(k+1) := Nat.mul_le_mul_right _ this
      _ < 2^32 := by
        rw [one_mul]; exact Nat.pow_lt_pow_right (by omega) hk
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rfl

@[spec] theorem loops_parent_spec (t : TreeNodeIndex) :
    ⦃ ⌜ loops_tni t < 2^30 ⌝ ⦄ parent t
    ⦃ ⇓ p => ⌜ ∀ m, 1 ≤ m → m ≤ 30 → loops_tni t < 2^m - 1 → loops_tni t ≠ 2^(m-1) - 1 →
      2 * p.val + 1 < 2^m - 1 ∧ loops_lv (loops_tni t) < loops_lv (2 * p.val + 1) ⌝ ⦄ := by
  unfold parent
  hax_mvcgen
  all_goals (try simp_all only [Nat.reducePow, forall_const, UScalar.ofNatCore_val_eq,
    UScalarTy.U32_numBits_eq, UScalar.val_and, UScalar.val_xor, UScalar.val_or])
  all_goals (try omega)
  all_goals (try (exfalso; scalar_tac))
  all_goals (try (
    obtain ⟨hk, hxk, hk0, hev⟩ := ‹(_ : Nat) ≤ 32 ∧ _›
    have h31 := ‹32 ≤ _ + 1›
    have := loops_k_le _ _ ‹loops_tni t < 2 ^ 30› hxk
    exfalso; omega))
  all_goals (first | omega | (
    obtain ⟨hk, hxk, hk0, hev⟩ := ‹(_ : Nat) ≤ 32 ∧ _›
    have hk1 := ‹_ + 1 < 32›
    have e := loops_idx_eq (loops_tni t) _ hk1
    have hkk := loops_parent_step_nom (loops_tni t) _ hk1 hxk (fun _ => hk0)
    simp only [e]
    first
    | (have := hkk.2.1
       exact ⟨by omega, by omega⟩)
    | (have hm1 := ‹1 ≤ _›
       have hm30 := ‹_ ≤ 30›
       have hlt := ‹loops_tni t < 2 ^ _ - 1›
       have hne := ‹loops_tni t ≠ 2 ^ (_ - 1) - 1›
       obtain ⟨hk2, hlv, p, hp, hodd, hpm, hlvp⟩ := loops_parent_step _ _ _ hm1 hm30 hlt hne hk hxk (fun _ => hk0)
       have hP : loops_pidx (loops_tni t) (loops_lv (loops_tni t)) = p := by rw [hlv, hp]; rfl
       rw [← hlv, hP]
       have h2 : 2 * ((p - 1) / 2) + 1 = p := by omega
       rw [h2]
       exact ⟨hpm, by omega⟩)))

theorem loops_dp_loop_spec (m : Nat) (hm1 : 1 ≤ m) (hm30 : m ≤ 30) (r : Std.U32)
    (d : alloc.vec.Vec ParentNodeIndex) (x : Std.U32) :
    ⦃ ⌜ r.val = 2^(m-1) - 1 ∧ x.val < 2^m - 1 ∧ d.val.length ≤ loops_lv x.val ⌝ ⦄
    direct_path_loop r d x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  intro hpre
  unfold direct_path_loop
  have := loop_spec
    (inv := fun s : alloc.vec.Vec ParentNodeIndex × Std.U32 =>
      s.2.val < 2^m - 1 ∧ s.1.val.length ≤ loops_lv s.2.val)
    (rel := (· < ·)) (termination := fun s => m - loops_lv s.2.val) wellFounded_lt
    (body := fun (s : alloc.vec.Vec ParentNodeIndex × Std.U32) => direct_path_loop.body r s.1 s.2)
    (init := (d, x)) (P := (⇓ _ => ⌜ True ⌝))
    (by simp_all) ?_
  · exact this trivial
  · rintro ⟨d1, x1⟩ ⟨hx1, hd1⟩
    have h2m : 2^m ≤ 2^30 := Nat.pow_le_pow_right (by omega) hm30
    have h2m1 : 2^(m-1) ≤ 2^29 := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [direct_path_loop.body]
    hax_mvcgen
    all_goals (
      have hb := ‹(x1 != r) = true›
      have hne : x1.val ≠ 2^(m-1) - 1 := by
        intro h; apply (bne_iff_ne).1 hb; apply UScalar.eq_of_val_eq; omega
      have hlvx := loops_lv_lt m x1.val hx1
      first
      | omega
      | scalar_tac
      | (have hh := ‹∀ m : Nat, 1 ≤ m → _›
         have := hh m hm1 hm30 (by omega) (by omega)
         first
         | omega
         | (have e1 := ‹(_ : U32).val = 2 * _ + 1›
            have e2 := ‹loops_tni _ = ↑x1›
            rw [e2] at this
            rw [e1]
            have := congrArg List.length ‹(_ : List ParentNodeIndex) = _ ++ [_]›
            simp only [List.length_append, List.length_singleton] at this
            refine ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩)))

theorem loops_log_pow_sub_one (m : Nat) (hm : 1 ≤ m) : Nat.log 2 (2^m - 1) = m - 1 := by
  have h1 : 1 ≤ 2^m := Nat.one_le_two_pow
  have h2 : 2^m = 2 * 2^(m-1) := by rw [← pow_succ']; congr 1; omega
  have h3 : 1 ≤ 2^(m-1) := Nat.one_le_two_pow
  rw [Nat.log_eq_iff (by omega)]
  refine ⟨by omega, ?_⟩
  have : 2^(m-1+1) = 2^m := by congr 1; omega
  omega

@[spec] theorem loops_root_spec (size : TreeSize) :
    ⦃ ⌜ 0 < size.val ⌝ ⦄ root size
    ⦃ ⇓ r => ⌜ ∀ m, 1 ≤ m → size.val + 1 = 2^m → loops_tni r = 2^(m-1) - 1 ⌝ ⦄ := by
  unfold root
  simp only [TreeSize.u32]
  hax_mvcgen
  · -- value
    rename_i m hm1 hsz
    have hs : size.val < 2^32 := by scalar_tac
    have hk := ‹↑size ≠ 0 → _› (by omega)
    have hlog : Nat.log 2 size.val = m - 1 := by
      rw [show size.val = 2^m - 1 by omega]; exact loops_log_pow_sub_one _ hm1
    have hk32 := ‹_ < 32›
    have e1 := ‹(_ : U32).val = 1 <<< _ % U32.size›
    have e2 := ‹(_ : U32).val = _ - _›
    have e3 := ‹loops_tni _ = _›
    simp only [Nat.shiftLeft_eq, one_mul, hk, hlog, UScalar.ofNatCore_val_eq] at e1 e2 e3 ⊢
    have h2 : 2^(m-1) < U32.size := by
      simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt h2] at e1
    omega
  · -- `1 << k` is nonzero
    have e1 := ‹(_ : U32).val = 1 <<< _ % U32.size›
    have hk32 := ‹_ < 32›
    have hlt := ‹(_ : U32).val < _›
    have h2 : 2^(‹Usize›.val) < U32.size := by
      simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq]
      exact Nat.pow_lt_pow_right (by omega) hk32
    simp only [Nat.shiftLeft_eq, one_mul, UScalar.ofNatCore_val_eq] at e1 hlt
    rw [Nat.mod_eq_of_lt h2] at e1
    have : 1 ≤ 2^(‹Usize›.val) := Nat.one_le_two_pow
    omega
  · -- shift amount in range
    have hk := ‹↑size ≠ 0 → _› (by omega)
    have hs : size.val < 2^32 := by scalar_tac
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hs
    omega

@[spec] theorem loops_leaf_count (size : TreeSize) :
    ⦃ ⌜ size.val < 2^32 - 1 ⌝ ⦄ TreeSize.leaf_count size ⦃ ⇓ r => ⌜ r.val = size.val / 2 + 1 ⌝ ⦄ := by
  unfold TreeSize.leaf_count
  hax_mvcgen <;> simp_all <;> scalar_tac

theorem loops_dp_pre_aux (node_index : LeafNodeIndex) (size : TreeSize)
    (h : (direct_path.pre node_index size).holds) :
    ⦃ ⌜ True ⌝ ⦄ (ok () : RustM Unit)
    ⦃ ⇓ _ => ⌜ 0 < size.val ∧ size.val ≤ 2^30 - 1 ∧ size.val &&& (size.val + 1) = 0 ∧
        node_index.val < size.val / 2 + 1 ⌝ ⦄ := by
  unfold direct_path.pre at h
  hax_mvcgen
  · have h0 := ‹size > 0#u32›
    simp only [gt_iff_lt, UScalar.lt_equiv] at h0
    have h1 := ‹size ≤ _›
    have h2 := ‹(_ : U32).val = 2^30 - 1›
    have h3 := congrArg UScalar.val ‹size &&& _ = 0#u32›
    have h4 := ‹(_ : UScalar UScalarTy.U32).val = size.val + _›
    have h5 := ‹(_ : U32).val = size.val / 2 + 1›
    have h6 := ‹decide (node_index < _) = true›
    simp only [UScalar.val_and, UScalar.ofNatCore_val_eq] at h3 h4
    simp only [decide_eq_true_eq, UScalar.lt_equiv] at h6
    simp only [UScalar.le_equiv] at h1
    rw [h4] at h3
    refine ⟨by simpa using h0, by omega, h3, by omega⟩
  · have h1 := ‹size ≤ _›
    have h2 := ‹(_ : U32).val = 2^30 - 1›
    simp only [UScalar.le_equiv] at h1
    omega

@[spec] theorem loops_dp_loop_spec' (r : Std.U32) (d : alloc.vec.Vec ParentNodeIndex) (x : Std.U32) :
    ⦃ ⌜ ∃ m, 1 ≤ m ∧ m ≤ 30 ∧ r.val = 2^(m-1) - 1 ∧ x.val < 2^m - 1 ∧
        d.val.length ≤ loops_lv x.val ⌝ ⦄
    direct_path_loop r d x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  intro ⟨m, hm1, hm30, h⟩
  exact loops_dp_loop_spec m hm1 hm30 r d x h

@[spec] theorem loops_Vec_new (T : Type) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.new T ⦃ ⇓ v => ⌜ v.val = [] ⌝ ⦄ := by
  unfold alloc.vec.Vec.new
  hax_mvcgen

theorem loops_dp_pre (node_index : LeafNodeIndex) (size : TreeSize)
    (h : (direct_path.pre node_index size).holds) :
    0 < size.val ∧ size.val ≤ 2^30 - 1 ∧ size.val &&& (size.val + 1) = 0 ∧
      node_index.val < size.val / 2 + 1 := by
  have := loops_dp_pre_aux node_index size h trivial
  simpa [WP.wp, PredTrans.apply] using this

theorem loops_direct_path_pos (node_index : LeafNodeIndex) (size : TreeSize) :
    direct_path.spec node_index size := by
  unfold direct_path.spec
  apply RustM.triple_of_pre
  intro hpre
  obtain ⟨hpos, hle, hand, hnode⟩ := loops_dp_pre node_index size hpre
  obtain ⟨m, hm⟩ := loops_pow_of_and size.val hand
  have hm1 : 1 ≤ m := by
    by_contra hc
    have : m = 0 := by omega
    subst this; simp at hm; omega
  have hm30 : m ≤ 30 := by
    by_contra hc
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 31 ≤ m by omega)
    omega
  have hp2 : 2^m = 2 * 2^(m-1) := by rw [← pow_succ']; congr 1; omega
  clear hpre
  unfold direct_path.post direct_path
  have h29 : 2^(m-1) ≤ 2^29 := Nat.pow_le_pow_right (by omega) (by omega)
  hax_mvcgen
  · have h1 := ‹∀ m : Nat, 1 ≤ m → size.val + 1 = 2^m → _› m hm1 hm
    omega
  · omega
  · refine ⟨m, hm1, hm30, ?_, ?_, ?_⟩
    · have h1 := ‹∀ m : Nat, 1 ≤ m → size.val + 1 = 2^m → _› m hm1 hm
      have h2 := ‹(_ : U32).val = loops_tni _›
      omega
    · have h2 := ‹(_ : U32).val = 2 * _›
      omega
    · have h2 := ‹(_ : alloc.vec.Vec ParentNodeIndex).val = []›
      rw [h2]; simp

theorem loops_direct_path_aux (node_index : LeafNodeIndex) (size : TreeSize)
    (hpos : 0 < size.val) (hle : size.val ≤ 2^30 - 1) (hand : size.val &&& (size.val + 1) = 0)
    (hnode : node_index.val < size.val / 2 + 1) :
    ⦃ ⌜ True ⌝ ⦄ direct_path node_index size ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨m, hm⟩ := loops_pow_of_and size.val hand
  have hm1 : 1 ≤ m := by
    by_contra hc
    have : m = 0 := by omega
    subst this; simp at hm; omega
  have hm30 : m ≤ 30 := by
    by_contra hc
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 31 ≤ m by omega)
    omega
  have hp2 : 2^m = 2 * 2^(m-1) := by rw [← pow_succ']; congr 1; omega
  unfold direct_path
  have h29 : 2^(m-1) ≤ 2^29 := Nat.pow_le_pow_right (by omega) (by omega)
  hax_mvcgen
  · have h1 := ‹∀ m : Nat, 1 ≤ m → size.val + 1 = 2^m → _› m hm1 hm
    omega
  · omega
  · refine ⟨m, hm1, hm30, ?_, ?_, ?_⟩
    · have h1 := ‹∀ m : Nat, 1 ≤ m → size.val + 1 = 2^m → _› m hm1 hm
      have h2 := ‹(_ : U32).val = loops_tni _›
      omega
    · have h2 := ‹(_ : U32).val = 2 * _›
      omega
    · have h2 := ‹(_ : alloc.vec.Vec ParentNodeIndex).val = []›
      rw [h2]; simp

@[spec] theorem loops_direct_path_triple (node_index : LeafNodeIndex) (size : TreeSize) :
    ⦃ ⌜ 0 < size.val ∧ size.val ≤ 2^30 - 1 ∧ size.val &&& (size.val + 1) = 0 ∧
        node_index.val < size.val / 2 + 1 ⌝ ⦄
    direct_path node_index size ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  intro ⟨h1, h2, h3, h4⟩
  exact loops_direct_path_aux node_index size h1 h2 h3 h4 trivial

@[spec] theorem loops_Vec_index (v : alloc.vec.Vec ParentNodeIndex) (i : Std.Usize) :
    ⦃ ⌜ i.val < v.val.length ⌝ ⦄
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT ParentNodeIndex) v i
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  intro hi
  have hi' : i.val < v.val.length := hi
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref
    alloc.vec.Vec.as_slice core.Slice.Insts.CoreOpsIndexIndex.index
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get
  simp [rust_primitives.sequence.seq_to_slice, rust_primitives.slice.slice_length,
    rust_primitives.slice.slice_index, Slice.len, Slice.index_usize]
  erw [bind_ok]
  simp only [hi', ite_true, List.getElem?_eq_getElem hi']
  simp only [bind_ok]
  exact (RustM.ok_spec (a := v.val[i.val]'hi') (Q := ⇓ _ => ⌜ True ⌝) trivial) trivial

theorem loops_cdp_loop_spec (xp yp cp : alloc.vec.Vec ParentNodeIndex) (len i : Std.Usize)
    (hx : len.val ≤ xp.val.length) (hy : len.val ≤ yp.val.length) (hi : i.val ≤ len.val)
    (hc : cp.val.length ≤ i.val) :
    ⦃ ⌜ True ⌝ ⦄ common_direct_path_loop xp yp cp len i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold common_direct_path_loop
  have := loop_spec
    (inv := fun s : alloc.vec.Vec ParentNodeIndex × Std.Usize =>
      s.2.val ≤ len.val ∧ s.1.val.length ≤ s.2.val)
    (rel := (· < ·)) (termination := fun s => len.val - s.2.val) wellFounded_lt
    (body := fun (s : alloc.vec.Vec ParentNodeIndex × Std.Usize) =>
      common_direct_path_loop.body xp yp len s.1 s.2)
    (init := (cp, i)) (P := (⇓ _ => ⌜ True ⌝))
    (by simp_all) ?_
  · intro _; exact this trivial
  · rintro ⟨c1, i1⟩ ⟨hi1, hc1⟩
    have hxp := xp.property
    have hyp := yp.property
    simp only [common_direct_path_loop.body]
    hax_mvcgen [ParentNodeIndex.Insts.CoreCmpPartialEqParentNodeIndex.eq]
    all_goals (try simp only [UScalar.lt_equiv] at *)
    all_goals (first
      | omega
      | (exfalso; scalar_tac)
      | (have h1 := ‹(_ : alloc.vec.Vec ParentNodeIndex).val = _ ++ [_]›
         have h2 := ‹(_ : UScalar UScalarTy.Usize).val = _ + _›
         simp only [UScalar.ofNatCore_val_eq, List.length_append, List.length_singleton] at h1 h2 ⊢
         have h3 := congrArg List.length h1
         simp only [List.length_append, List.length_singleton] at h3
         refine ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩))

@[spec] theorem loops_cdp_loop_spec' (xp yp cp : alloc.vec.Vec ParentNodeIndex) (len i : Std.Usize) :
    ⦃ ⌜ len.val ≤ xp.val.length ∧ len.val ≤ yp.val.length ∧ i.val ≤ len.val ∧
        cp.val.length ≤ i.val ⌝ ⦄
    common_direct_path_loop xp yp cp len i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  intro ⟨h1, h2, h3, h4⟩
  exact loops_cdp_loop_spec xp yp cp len i h1 h2 h3 h4 trivial

theorem loops_cdp_pre_aux (x y : LeafNodeIndex) (size : TreeSize)
    (h : (common_direct_path.pre x y size).holds) :
    ⦃ ⌜ True ⌝ ⦄ (ok () : RustM Unit)
    ⦃ ⇓ _ => ⌜ 0 < size.val ∧ size.val ≤ 2^30 - 1 ∧ size.val &&& (size.val + 1) = 0 ∧
        x.val < size.val / 2 + 1 ∧ y.val < size.val / 2 + 1 ⌝ ⦄ := by
  unfold common_direct_path.pre at h
  hax_mvcgen
  · have h0 := ‹size > 0#u32›
    simp only [gt_iff_lt, UScalar.lt_equiv] at h0
    have h1 := ‹size ≤ _›
    have h2 := ‹(_ : U32).val = 2^30 - 1›
    have h3 := congrArg UScalar.val ‹size &&& _ = 0#u32›
    have h4 := ‹(_ : UScalar UScalarTy.U32).val = size.val + _›
    have h5 := ‹(_ : U32).val = size.val / 2 + 1›
    have h6 := ‹x < _›
    have h7 := ‹decide (y < _) = true›
    simp only [UScalar.val_and, UScalar.ofNatCore_val_eq] at h3 h4
    simp only [decide_eq_true_eq, UScalar.lt_equiv] at h6 h7
    simp only [UScalar.le_equiv] at h1
    rw [h4] at h3
    refine ⟨by simpa using h0, by omega, h3, by omega, by omega⟩
  · have h1 := ‹size ≤ _›
    have h2 := ‹(_ : U32).val = 2^30 - 1›
    simp only [UScalar.le_equiv] at h1
    omega

theorem loops_cdp_pos (x y : LeafNodeIndex) (size : TreeSize) :
    common_direct_path.spec x y size := by
  unfold common_direct_path.spec
  apply RustM.triple_of_pre
  intro hpre
  have hp := loops_cdp_pre_aux x y size hpre trivial
  simp only [WP.wp, PredTrans.apply] at hp
  obtain ⟨hpos, hle, hand, hx, hy⟩ := hp
  clear hpre
  unfold common_direct_path.post common_direct_path
  hax_mvcgen [alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut, alloc.vec.Vec.as_mut_slice,
    core.slice.Slice.reverse, alloc.vec.Vec.len, core.Usize.Insts.CoreCmpOrd.min]
  have hr := ‹(_ : alloc.vec.Vec ParentNodeIndex).val = []›
  simp [hr, Slice.len]
  split_ifs <;> simp [Usize.ofNatCore] <;> omega

/- Finding: the first version of the contracts of `direct_path` and
`common_direct_path` lacked `size.0 > 0`; `size = 0`, `node_index = 0` satisfied the
precondition (`0 & 1 == 0`, `leaf_count 0 = 1`) but `root 0` fails `debug_assert!(size > 0)`
(proved: `direct_path 0 0 = .fail .panic`). The contracts now require `size.0 > 0`. -/

@[spec]
theorem binary_tree.array_representation.treemath.direct_path.spec.proof
   (node_index : binary_tree.array_representation.treemath.LeafNodeIndex)
  (size : binary_tree.array_representation.treemath.TreeSize) :
  binary_tree.array_representation.treemath.direct_path.spec node_index size
  := by
  exact loops_direct_path_pos node_index size

@[spec]
theorem
  binary_tree.array_representation.treemath.lowest_common_ancestor.spec.proof
   (x : binary_tree.array_representation.treemath.LeafNodeIndex)
  (y : binary_tree.array_representation.treemath.LeafNodeIndex) :
  binary_tree.array_representation.treemath.lowest_common_ancestor.spec x y
  := by
  exact loops_lca_proof x y

@[spec]
theorem binary_tree.array_representation.treemath.common_direct_path.spec.proof
   (x : binary_tree.array_representation.treemath.LeafNodeIndex)
  (y : binary_tree.array_representation.treemath.LeafNodeIndex)
  (size : binary_tree.array_representation.treemath.TreeSize) :
  binary_tree.array_representation.treemath.common_direct_path.spec x y size
  := by
  exact loops_cdp_pos x y size

#print axioms binary_tree.array_representation.treemath.lowest_common_ancestor.spec.proof
#print axioms binary_tree.array_representation.treemath.direct_path.spec.proof
#print axioms loops_direct_path_pos
#print axioms loops_cdp_pos
end openmls
