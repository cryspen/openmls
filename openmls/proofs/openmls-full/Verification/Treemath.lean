/- Proofs of the treemath obligations (straight-line functions). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Assumptions.CoreSpecs
import OpenmlsFull.Verification.HaxLemmas
import OpenmlsFull.Verification.Gen.Trivial
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.ambiguousOpen false
namespace openmls
open binary_tree.array_representation.treemath

/-! ## Arithmetic helpers on `leading_zeros` / `log2` -/

theorem lz_le (x : Std.U32) (h : x ≠ 0#u32) :
    (Aeneas.Std.core.num.U32.leading_zeros x).val ≤ 31 := by
  have hx : x.bv ≠ 0 := by
    intro h'; apply h; cases x; subst h'; first | decide | simp | rfl
  simp only [Aeneas.Std.core.num.U32.leading_zeros, BitVec.leadingZeros, hx, ite_false]
  simp only [UScalar.val, UScalarTy.U32_numBits_eq, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
  have := Nat.mod_le (32 - Nat.log 2 x.bv.toNat - 1) (2^32)
  omega

theorem log_lt32 (x : Std.U32) (hx : x.val ≠ 0) : Nat.log 2 x.val < 32 := by
  apply Nat.log_lt_of_lt_pow hx
  have := x.hBounds; simpa [UScalarTy.U32_numBits_eq] using this

theorem log_lt31 (x : Std.U32) (hx : x.val ≠ 0) (h : x.val < 2^31) : Nat.log 2 x.val < 31 :=
  Nat.log_lt_of_lt_pow hx h

theorem lz_val (x : Std.U32) (h : x ≠ 0#u32) :
    (Aeneas.Std.core.num.U32.leading_zeros x).val = 31 - Nat.log 2 x.val := by
  have hx : x.bv ≠ 0 := by
    intro h'; apply h; cases x; subst h'; decide
  have hlt : Nat.log 2 x.val < 32 := by
    apply Nat.log_lt_of_lt_pow
    · intro h0; apply hx; apply BitVec.eq_of_toNat_eq; simpa using h0
    · have := x.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  simp only [Aeneas.Std.core.num.U32.leading_zeros, BitVec.leadingZeros, hx, ite_false]
  simp only [UScalar.val, UScalarTy.U32_numBits_eq, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
  have : x.bv.toNat = x.val := rfl
  rw [this]
  omega

/-- Exact value of `log2` (`Nat.log 2`, and `0` on `0`). -/
theorem log2_ok (x : Std.U32) :
    ∃ r, log2 x = ok r ∧ (x.val = 0 → r.val = 0) ∧ (x.val ≠ 0 → r.val = Nat.log 2 x.val) := by
  apply Aeneas.Std.triple_iff_exists_ok.mp
  unfold log2
  simp only [core.num.U32.leading_zeros, rust_primitives.arithmetic.leading_zeros_u32]
  hax_mvcgen
  all_goals (try have := lz_val x (by assumption))
  all_goals (try have := lz_le x (by assumption))
  all_goals (try simp_all)
  all_goals (first | omega | (have := log_lt32 x (by assumption); omega))

/-! ## Constants and `valid` -/

macro "const_tac" : tactic => `(tactic| (
  hax_mvcgen
  all_goals (try simp_all [U32.size, UScalarTy.U32_numBits_eq, U32.numBits])
  all_goals (try scalar_tac)))

theorem MAX_TREE_SIZE_eq : MAX_TREE_SIZE = ok 1073741823#u32 := by
  have : ⦃ ⌜ True ⌝ ⦄ MAX_TREE_SIZE ⦃ ⇓ r => ⌜ r.val = 1073741823 ⌝ ⦄ := by
    unfold MAX_TREE_SIZE; const_tac
  obtain ⟨r, h, h2⟩ := Aeneas.Std.triple_iff_exists_ok.mp this
  rw [h]; congr; exact UScalar.eq_of_val_eq h2
theorem MAX_TREE_INDEX_eq : MAX_TREE_INDEX = ok 1073741822#u32 := by
  have : ⦃ ⌜ True ⌝ ⦄ MAX_TREE_INDEX ⦃ ⇓ r => ⌜ r.val = 1073741822 ⌝ ⦄ := by
    unfold MAX_TREE_INDEX; rw [MAX_TREE_SIZE_eq]; const_tac
  obtain ⟨r, h, h2⟩ := Aeneas.Std.triple_iff_exists_ok.mp this
  rw [h]; congr; exact UScalar.eq_of_val_eq h2
-- The `@[spec]`s of `MAX_TREE_SIZE` / `MAX_TREE_INDEX` are the generated `*.pf_trivial` (`Gen/Trivial.lean`).

theorem MAX_LEAF_eq : MAX_LEAF = ok 536870911#u32 := by
  have : ⦃ ⌜ True ⌝ ⦄ MAX_LEAF ⦃ ⇓ r => ⌜ r.val = 536870911 ⌝ ⦄ := by
    unfold MAX_LEAF; rw [MAX_TREE_INDEX_eq]; const_tac
  obtain ⟨r, h, h2⟩ := Aeneas.Std.triple_iff_exists_ok.mp this
  rw [h]; congr; exact UScalar.eq_of_val_eq h2
theorem MAX_PARENT_eq : MAX_PARENT = ok 536870910#u32 := by
  have : ⦃ ⌜ True ⌝ ⦄ MAX_PARENT ⦃ ⇓ r => ⌜ r.val = 536870910 ⌝ ⦄ := by
    unfold MAX_PARENT; rw [MAX_LEAF_eq]; const_tac
  obtain ⟨r, h, h2⟩ := Aeneas.Std.triple_iff_exists_ok.mp this
  rw [h]; congr; exact UScalar.eq_of_val_eq h2

/-- Arithmetic meaning of `TreeNodeIndex.valid`. -/
def TNIvalid : TreeNodeIndex → Prop
  | .Leaf i => i.val ≤ 536870911
  | .Parent i => i.val ≤ 536870910

instance (x : TreeNodeIndex) : Decidable (TNIvalid x) := by
  unfold TNIvalid; cases x <;> infer_instance

theorem TNI_valid_eq (x : TreeNodeIndex) :
    TreeNodeIndex.valid x = ok (decide (TNIvalid x)) := by
  rcases x with i | i
  · simp [TreeNodeIndex.valid, LeafNodeIndex.valid, MAX_LEAF_eq, TNIvalid]
  · simp [TreeNodeIndex.valid, ParentNodeIndex.valid, MAX_PARENT_eq, TNIvalid]

@[spec] theorem TNI_valid_spec (x : TreeNodeIndex) :
    ⦃ ⌜ True ⌝ ⦄ TreeNodeIndex.valid x ⦃ ⇓ b => ⌜ b = true ↔ TNIvalid x ⌝ ⦄ :=
  triple_iff_exists_ok.mpr ⟨_, TNI_valid_eq x, by simp⟩

theorem valid_of_holds (x : TreeNodeIndex)
    (h : ((fun a => a = true) <$> TreeNodeIndex.valid x).holds) : TNIvalid x := by
  obtain ⟨a, ha, hp⟩ := triple_iff_exists_ok.mp h
  rw [TNI_valid_eq] at ha
  simp [Functor.map] at ha
  simpa [← ha] using hp

/-! ## Specs of the callees, usable by `hax_mvcgen` -/

@[spec] theorem level_spec (x : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄ level x
    ⦃ ⇓ r => ⌜ r.val ≤ 32 ∧ (x.val % 2 = 1 → 0 < r.val) ∧ (x.val % 2 = 0 → r.val = 0) ∧
        (x.val < 2^30 - 1 → r.val ≤ 29) ⌝ ⦄ := by
  unfold level
  obtain ⟨r, h1, h2, h3, h4⟩ := core.num.U32.trailing_ones.spec x
  rw [h1]
  have hc : (UScalar.cast .Usize r).val = r.val := by scalar_tac
  have hmod : ∀ i, x.val.testBit i = true → i = 0 → x.val % 2 = 1 := by
    intro i hi e; subst e; simpa [Nat.testBit_zero] using hi
  have hlow : ∀ n, (∀ i < n, x.val.testBit i) → 2^n - 1 ≤ x.val := by
    intro n h
    have h1 : x.val % 2^n = 2^n - 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < n
      · simp [hi, h i hi]
      · simp [hi]
    have := Nat.mod_le x.val (2^n); omega
  refine triple_iff_exists_ok.mpr ⟨UScalar.cast .Usize r, by simp, ?_⟩
  rw [hc]
  refine ⟨h2, ?_, ?_, ?_⟩
  · intro hx
    by_contra hr
    have h0 : r.val = 0 := by omega
    have := h4 (by omega); rw [h0] at this
    simp [Nat.testBit_zero] at this; omega
  · intro hx
    by_contra hr
    have := h3 0 (by omega)
    simp [Nat.testBit_zero] at this; omega
  · intro hx
    by_contra hr
    have := hlow 30 (fun i hi => h3 i (by omega))
    omega

@[spec] theorem pni_to_tree_index_spec (i : ParentNodeIndex) :
    ⦃ ⌜ i.val ≤ 2147483647 ⌝ ⦄ ParentNodeIndex.to_tree_index i
    ⦃ ⇓ r => ⌜ r.val = 2 * i.val + 1 ⌝ ⦄ := by
  unfold ParentNodeIndex.to_tree_index
  hax_mvcgen
  all_goals (try simp_all [U32.rMax, U32.max, UScalarTy.U32_numBits_eq, U32.numBits])
  all_goals (first | omega | scalar_tac)

@[spec] theorem pni_from_tree_index_spec (n : Std.U32) :
    ⦃ ⌜ n.val % 2 = 1 ⌝ ⦄ ParentNodeIndex.from_tree_index n
    ⦃ ⇓ r => ⌜ r.val = n.val / 2 ∧ r.val ≤ 2147483647 ⌝ ⦄ := by
  unfold ParentNodeIndex.from_tree_index
  have hb := n.hBounds
  simp only [UScalarTy.U32_numBits_eq] at hb
  hax_mvcgen
  all_goals (try simp_all [U32.size, UScalarTy.U32_numBits_eq, U32.numBits])
  all_goals omega

@[spec] theorem lni_from_tree_index_spec (n : Std.U32) :
    ⦃ ⌜ n.val % 2 = 0 ⌝ ⦄ LeafNodeIndex.from_tree_index n
    ⦃ ⇓ r => ⌜ r.val = n.val / 2 ⌝ ⦄ := by
  unfold LeafNodeIndex.from_tree_index
  simp only [core.num.U32.is_multiple_of]
  hax_mvcgen
  all_goals (try simp_all [U32.size, UScalarTy.U32_numBits_eq, U32.numBits])
  all_goals omega

@[spec] theorem u32_cmp_spec (a b : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄ core.U32.Insts.CoreCmpOrd.cmp a b ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_iff_exists_ok.mpr ⟨_, rfl, trivial⟩

/-! ## Bit-twiddling for `parent` -/

theorem parent_odd (x k b : Nat) (h0 : k = 0 → x % 2 = 0) (h1 : 0 < k → x % 2 = 1) :
    ((x ||| ((1 <<< k) % 2^32)) ^^^ ((b <<< (k+1)) % 2^32)) % 2 = 1 := by
  have : (((x ||| ((1 <<< k) % 2^32)) ^^^ ((b <<< (k+1)) % 2^32))).testBit 0 = true := by
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; have := h0 rfl; simp [Nat.testBit_zero, this]
    · have := h1 hk; simp [Nat.testBit_zero, this]
  simpa [Nat.testBit_zero] using this

theorem parent_odd' (x : Std.U32) (k : Std.Usize) (b : Std.U32)
    (h0 : k.val = 0 → x.val % 2 = 0) (h1 : 0 < k.val → x.val % 2 = 1) :
    ((x.val ||| (↑(1#u32) <<< k.val) % 2 ^ U32.numBits) ^^^
      (b.val <<< (k.val + ↑(1#usize))) % 2 ^ U32.numBits) % 2 = 1 := by
  have := parent_odd x.val k.val b.val h0 h1
  simpa [UScalarTy.U32_numBits_eq, U32.numBits] using this

macro "fin_arith" : tactic => `(tactic| (
  all_goals (try simp_all [U32.rMax, U32.max, UScalarTy.U32_numBits_eq, U32.numBits])
  all_goals (first | omega | (apply UScalar.eq_of_val_eq; omega) | scalar_tac)))

/-! ## The obligations -/

@[spec]
theorem binary_tree.array_representation.treemath.TreeNodeIndex.new.spec.proof
   (index : Std.U32) :
  binary_tree.array_representation.treemath.TreeNodeIndex.new.spec index
  := by
  unfold binary_tree.array_representation.treemath.TreeNodeIndex.new.spec binary_tree.array_representation.treemath.TreeNodeIndex.new
  simp only [core.num.U32.is_multiple_of]
  hax_mvcgen
  all_goals (try simp_all [U32.size, UScalarTy.U32_numBits_eq, U32.numBits])
  all_goals omega

@[spec]
theorem
  binary_tree.array_representation.treemath.LeafNodeIndex.to_tree_index.spec.proof
   (self : binary_tree.array_representation.treemath.LeafNodeIndex) :
  binary_tree.array_representation.treemath.LeafNodeIndex.to_tree_index.spec
  self
  := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.to_tree_index.spec binary_tree.array_representation.treemath.LeafNodeIndex.to_tree_index
  apply RustM.triple_of_pre
  intro h
  hax_mvcgen
  fin_arith

@[spec]
theorem binary_tree.array_representation.treemath.TreeNodeIndex.u32.spec.proof
   (self : binary_tree.array_representation.treemath.TreeNodeIndex) :
  binary_tree.array_representation.treemath.TreeNodeIndex.u32.spec self
  := by
  unfold binary_tree.array_representation.treemath.TreeNodeIndex.u32.spec binary_tree.array_representation.treemath.TreeNodeIndex.u32
  apply RustM.triple_of_pre
  intro h
  have hv := valid_of_holds self h
  simp only [binary_tree.array_representation.treemath.TreeNodeIndex.u32.post, MAX_TREE_INDEX_eq]
  rcases self with i | i <;> simp only [TNIvalid] at hv <;> (
    hax_mvcgen
    all_goals (try simp_all [U32.rMax, U32.max, U32.size, UScalarTy.U32_numBits_eq, U32.numBits])
    all_goals (first | omega | scalar_tac))

@[spec]
theorem binary_tree.array_representation.treemath.left.spec.proof
  (index : binary_tree.array_representation.treemath.ParentNodeIndex) :
  binary_tree.array_representation.treemath.left.spec index
  := by
  unfold binary_tree.array_representation.treemath.left.spec binary_tree.array_representation.treemath.left
  apply RustM.triple_of_pre
  intro h
  hax_mvcgen
  fin_arith

@[spec]
theorem binary_tree.array_representation.treemath.right.spec.proof
  (index : binary_tree.array_representation.treemath.ParentNodeIndex) :
  binary_tree.array_representation.treemath.right.spec index
  := by
  unfold binary_tree.array_representation.treemath.right.spec binary_tree.array_representation.treemath.right
  apply RustM.triple_of_pre
  intro h
  hax_mvcgen
  fin_arith

@[spec] theorem parent_spec (x : TreeNodeIndex) :
    ⦃ ⌜ TNIvalid x ⌝ ⦄ parent x ⦃ ⇓ r => ⌜ r.val ≤ 2147483647 ⌝ ⦄ := by
  unfold parent
  hax_mvcgen
  all_goals (try simp only [UScalar.val_xor, UScalar.val_or, U32.size, *])
  all_goals (first | omega | scalar_tac | exact parent_odd' _ _ _ (by omega) (by omega))

@[spec]
theorem binary_tree.array_representation.treemath.parent.spec.proof
  (x : binary_tree.array_representation.treemath.TreeNodeIndex) :
  binary_tree.array_representation.treemath.parent.spec x
  := by
  unfold binary_tree.array_representation.treemath.parent.spec
  apply RustM.triple_of_pre
  intro h
  have hv := valid_of_holds x h
  hax_mvcgen
  all_goals (try simp_all)

@[spec]
theorem binary_tree.array_representation.treemath.is_node_in_tree.spec.proof
   (node_index : binary_tree.array_representation.treemath.TreeNodeIndex)
  (size : binary_tree.array_representation.treemath.TreeSize) :
  binary_tree.array_representation.treemath.is_node_in_tree.spec node_index
  size
  := by
  unfold binary_tree.array_representation.treemath.is_node_in_tree.spec
    binary_tree.array_representation.treemath.is_node_in_tree
  simp only [TreeSize.u32]
  hax_mvcgen
  all_goals (try simp_all)
  all_goals (try omega)

@[spec]
theorem binary_tree.array_representation.treemath.log2.spec.proof (x : Std.U32)
  : binary_tree.array_representation.treemath.log2.spec x
  := by
  unfold binary_tree.array_representation.treemath.log2.spec binary_tree.array_representation.treemath.log2
  simp only [core.num.U32.leading_zeros, rust_primitives.arithmetic.leading_zeros_u32]
  hax_mvcgen
  all_goals (try have := lz_le x (by assumption))
  all_goals (try simp_all)
  all_goals omega

@[spec]
theorem binary_tree.array_representation.treemath.level.spec.proof
  (index : Std.U32) :
  binary_tree.array_representation.treemath.level.spec index
  := by
  unfold binary_tree.array_representation.treemath.level.spec
  hax_mvcgen
  all_goals (try simp_all)
  all_goals (first | omega | scalar_tac)

@[spec]
theorem binary_tree.array_representation.treemath.root.spec.proof
  (size : binary_tree.array_representation.treemath.TreeSize) :
  binary_tree.array_representation.treemath.root.spec size
  := by
  unfold binary_tree.array_representation.treemath.root.spec
    binary_tree.array_representation.treemath.root
  apply RustM.triple_of_pre
  intro h
  obtain ⟨r, h1, h2, h3⟩ := log2_ok size
  simp only [TreeSize.u32, h1, Std.bind_ok, Bind.bind]
  hax_mvcgen
  all_goals (try simp_all [U32.size, UScalarTy.U32_numBits_eq, U32.numBits, Nat.shiftLeft_eq])
  all_goals (
    have hr : r.val ≤ 31 := by
      have := h3 (by omega); have := log_lt32 size (by omega); omega
    have hp : 1 ≤ 2^r.val := Nat.one_le_two_pow
    have hp2 : 2^r.val < 2^32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    first | omega | scalar_tac)

@[spec]
theorem binary_tree.array_representation.treemath.sibling.spec.proof
  (index : binary_tree.array_representation.treemath.TreeNodeIndex) :
  binary_tree.array_representation.treemath.sibling.spec index
  := by
  unfold binary_tree.array_representation.treemath.sibling.spec
    binary_tree.array_representation.treemath.sibling
  apply RustM.triple_of_pre
  intro h
  have hv := valid_of_holds index h
  hax_mvcgen
  all_goals (try simp_all [U32.rMax, U32.max, UScalarTy.U32_numBits_eq, U32.numBits])
  all_goals (try omega)

@[spec]
theorem
  binary_tree.array_representation.treemath.ParentNodeIndex.to_tree_index.spec.proof
   (self : binary_tree.array_representation.treemath.ParentNodeIndex) :
  binary_tree.array_representation.treemath.ParentNodeIndex.to_tree_index.spec
  self
  := by
  unfold binary_tree.array_representation.treemath.ParentNodeIndex.to_tree_index.spec
    binary_tree.array_representation.treemath.ParentNodeIndex.to_tree_index
  apply RustM.triple_of_pre
  intro h
  hax_mvcgen
  fin_arith

@[spec]
theorem
  binary_tree.array_representation.treemath.TreeSize.leaf_is_left.spec.proof
   (self : binary_tree.array_representation.treemath.TreeSize)
  (leaf_index : binary_tree.array_representation.treemath.LeafNodeIndex) :
  binary_tree.array_representation.treemath.TreeSize.leaf_is_left.spec self
  leaf_index
  := by
  unfold binary_tree.array_representation.treemath.TreeSize.leaf_is_left.spec
    binary_tree.array_representation.treemath.TreeSize.leaf_is_left
  simp only [TreeSize.leaf_count, LeafNodeIndex.u32]
  hax_mvcgen
  fin_arith

@[spec]
theorem binary_tree.array_representation.treemath.TreeSize.new.spec.proof
   (nodes : Std.U32) :
  binary_tree.array_representation.treemath.TreeSize.new.spec nodes
  := by
  unfold binary_tree.array_representation.treemath.TreeSize.new.spec
    binary_tree.array_representation.treemath.TreeSize.new
  apply RustM.triple_of_pre
  intro h
  obtain ⟨r, h1, h2, h3⟩ := log2_ok nodes
  rw [h1]
  hax_mvcgen
  all_goals (try simp_all [U32.size, UScalarTy.U32_numBits_eq, U32.numBits, Nat.shiftLeft_eq])
  all_goals (
    have hr : r.val ≤ 30 := by
      by_cases h0 : nodes.val = 0
      · have := h2 h0; omega
      · have := log_lt31 nodes h0 (by omega); have := h3 h0; omega
    have hp : 2 ≤ 2^(r.val+1) := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(r.val+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp2 : 2^(r.val+1) < 2^32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    first | omega | scalar_tac)

@[spec]
theorem
  binary_tree.array_representation.treemath.LeafNodeIndex.from_tree_index.spec.proof
   (node_index : Std.U32) :
  binary_tree.array_representation.treemath.LeafNodeIndex.from_tree_index.spec
  node_index
  := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.from_tree_index.spec
    binary_tree.array_representation.treemath.LeafNodeIndex.from_tree_index
  apply RustM.triple_of_pre
  intro h
  simp only [core.num.U32.is_multiple_of]
  hax_mvcgen
  fin_arith

@[spec]
theorem
  binary_tree.array_representation.treemath.ParentNodeIndex.from_tree_index.spec.proof
   (node_index : Std.U32) :
  binary_tree.array_representation.treemath.ParentNodeIndex.from_tree_index.spec
  node_index
  := by
  unfold binary_tree.array_representation.treemath.ParentNodeIndex.from_tree_index.spec
    binary_tree.array_representation.treemath.ParentNodeIndex.from_tree_index
  apply RustM.triple_of_pre
  intro h
  
  hax_mvcgen
  fin_arith

@[spec]
theorem binary_tree.array_representation.treemath.TreeSize.inc.spec.proof
   (self : binary_tree.array_representation.treemath.TreeSize) :
  binary_tree.array_representation.treemath.TreeSize.inc.spec self
  := by
  unfold binary_tree.array_representation.treemath.TreeSize.inc.spec
    binary_tree.array_representation.treemath.TreeSize.inc
  apply RustM.triple_of_pre
  intro h
  hax_mvcgen
  fin_arith

@[spec]
theorem binary_tree.array_representation.treemath.TreeSize.dec.spec.proof
   (self : binary_tree.array_representation.treemath.TreeSize) :
  binary_tree.array_representation.treemath.TreeSize.dec.spec self
  := by
  unfold binary_tree.array_representation.treemath.TreeSize.dec.spec
    binary_tree.array_representation.treemath.TreeSize.dec
  apply RustM.triple_of_pre
  intro h
  simp only [core.num.U32.div_ceil]
  hax_mvcgen
  fin_arith

end openmls
