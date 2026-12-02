/- panic freedom of the treemath index helpers, the `group/mod.rs`
and `public_group/mod.rs` accessors, and the node clones / defaults. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.TreeWF
import OpenmlsFull.Verification.Treemath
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
set_option linter.unusedSimpArgs false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace openmls

/-! ## Comparisons -/

@[spec] theorem binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd.cmp.pf
  (self : binary_tree.array_representation.treemath.LeafNodeIndex)
  (other : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd.cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd.cmp
  hax_mvcgen

/-- `LeafNodeIndex` comparison is the `u32` one (pure). -/
theorem LeafNodeIndex_cmp_eq (a b : binary_tree.array_representation.treemath.LeafNodeIndex) :
    binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd.cmp a b
      = ok (ordOfNat a.val b.val) := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd.cmp
  exact u32_cmp_eq a b

theorem LeafNodeIndex_OrdBy :
    OrdBy binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd
      (fun a b => ordOfNat a.val b.val) := by
  intro a b; exact LeafNodeIndex_cmp_eq a b

@[spec] theorem binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpPartialOrdLeafNodeIndex.partial_cmp.pf
  (self : binary_tree.array_representation.treemath.LeafNodeIndex)
  (other : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpPartialOrdLeafNodeIndex.partial_cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpPartialOrdLeafNodeIndex.partial_cmp
  hax_mvcgen

@[spec] theorem group.GroupEpoch.Insts.CoreCmpOrd.cmp.pf
  (self : group.GroupEpoch)
  (other : group.GroupEpoch) :
  ⦃ ⌜ True ⌝ ⦄
  group.GroupEpoch.Insts.CoreCmpOrd.cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.GroupEpoch.Insts.CoreCmpOrd.cmp
  hax_mvcgen

/-! ## Accessors -/

@[spec] theorem group.public_group.PublicGroup.ciphersuite.pf
  (self : group.public_group.PublicGroup) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.PublicGroup.ciphersuite self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.PublicGroup.ciphersuite
  hax_mvcgen

@[spec] theorem group.public_group.PublicGroup.group_id.pf
  (self : group.public_group.PublicGroup) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.PublicGroup.group_id self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.PublicGroup.group_id
  hax_mvcgen

@[spec] theorem group.public_group.PublicGroup.version.pf
  (self : group.public_group.PublicGroup) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.PublicGroup.version self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.PublicGroup.version
  hax_mvcgen

@[spec] theorem treesync.treekem.UpdatePath.impl.nodes.pf
  (self : treesync.treekem.UpdatePath) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.treekem.UpdatePath.impl.nodes self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.treekem.UpdatePath.impl.nodes
  hax_mvcgen

/-! ## Treemath index helpers

Preconditions (`pf_hypotheses.txt`) are those of the hax contracts in `treemath.rs`:
`to_tree_index` requires `self <= u32::MAX / 2`, `TreeNodeIndex::u32` requires `self.valid()`,
`TreeSize::new` requires `nodes < 1 << 31`. Below `validate_commit` they are only called under these conditions
(`is_node_in_tree` checks `valid()` first; `tree_size` passes at most `MAX_TREE_SIZE`). -/

@[spec] theorem binary_tree.array_representation.treemath.LeafNodeIndex.usize.pf
  (self : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.LeafNodeIndex.usize self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.usize
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.treemath.LeafNodeIndex.valid.pf
  (self : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.LeafNodeIndex.valid self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.valid
  rw [MAX_LEAF_eq]; hax_mvcgen

@[spec] theorem binary_tree.array_representation.treemath.ParentNodeIndex.valid.pf
  (self : binary_tree.array_representation.treemath.ParentNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.ParentNodeIndex.valid self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.ParentNodeIndex.valid
  rw [MAX_PARENT_eq]; hax_mvcgen

@[spec] theorem binary_tree.array_representation.treemath.TreeNodeIndex.valid.pf
  (self : binary_tree.array_representation.treemath.TreeNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.TreeNodeIndex.valid self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_iff_exists_ok.mpr ⟨_, TNI_valid_eq self, trivial⟩

@[spec] theorem binary_tree.array_representation.treemath.LeafNodeIndex.to_tree_index.pf
  (self : binary_tree.array_representation.treemath.LeafNodeIndex)
  (h : self.val ≤ 2147483647) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.LeafNodeIndex.to_tree_index self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.to_tree_index
  hax_mvcgen
  scalar_tac

@[spec] theorem binary_tree.array_representation.treemath.ParentNodeIndex.to_tree_index.pf
  (self : binary_tree.array_representation.treemath.ParentNodeIndex)
  (h : self.val ≤ 2147483647) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.ParentNodeIndex.to_tree_index self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.ParentNodeIndex.to_tree_index
  hax_mvcgen <;> scalar_tac

@[spec] theorem binary_tree.array_representation.treemath.TreeNodeIndex.u32.pf
  (self : binary_tree.array_representation.treemath.TreeNodeIndex)
  (h : binary_tree.array_representation.treemath.TreeNodeIndex.valid self = ok true) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.TreeNodeIndex.u32 self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hv : TNIvalid self := by
    rw [TNI_valid_eq] at h; simpa using h
  unfold binary_tree.array_representation.treemath.TreeNodeIndex.u32
  rcases self with i | i <;> simp only [TNIvalid] at hv <;> (
    hax_mvcgen
    all_goals (try simp_all [U32.rMax, U32.max, U32.size, UScalarTy.U32_numBits_eq, U32.numBits])
    all_goals (first | omega | scalar_tac))

@[spec] theorem binary_tree.array_representation.treemath.TreeSize.leaf_count.pf
  (self : binary_tree.array_representation.treemath.TreeSize) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.TreeSize.leaf_count self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.TreeSize.leaf_count
  hax_mvcgen
  all_goals (exfalso; scalar_tac)

/-- `leaf_count` is `size / 2 + 1`. -/
@[spec] theorem TreeSize_leaf_count_spec (self : binary_tree.array_representation.treemath.TreeSize) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.TreeSize.leaf_count self
  ⦃ ⇓ r => ⌜ r.val = self.val / 2 + 1 ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.TreeSize.leaf_count
  hax_mvcgen
  all_goals (first | scalar_tac | (exfalso; scalar_tac))

@[spec] theorem binary_tree.array_representation.treemath.log2.pf
  (x : Std.U32) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.log2 x
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, h1, -⟩ := log2_ok x
  exact triple_iff_exists_ok.mpr ⟨r, h1, trivial⟩

/-- `TreeSize::new(n)` (n < 2^31) is `2^(log2 n + 1) - 1`: at least `n`, at least 1, and at most
`2n - 1` for `n ≥ 1` (the smallest full tree with `n` nodes). -/
theorem TreeSize_new_spec (nodes : Std.U32) (h : nodes.val < 2147483648) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.TreeSize.new nodes
  ⦃ ⇓ r => ⌜ 0 < r.val ∧ nodes.val ≤ r.val ∧ (1 ≤ nodes.val → r.val ≤ 2 * nodes.val - 1) ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.TreeSize.new
  obtain ⟨r, h1, h2, h3⟩ := log2_ok nodes
  rw [h1]
  have hr : r.val ≤ 30 := by
    by_cases h0 : nodes.val = 0
    · have := h2 h0; omega
    · have := log_lt31 nodes h0 (by omega); have := h3 h0; omega
  have hp : 2 ≤ 2^(r.val+1) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(r.val+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 2^(r.val+1) < 2^32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlo : nodes.val + 1 ≤ 2^(r.val+1) := by
    by_cases h0 : nodes.val = 0
    · omega
    · have h3' := h3 h0
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) nodes.val
      rw [h3']; rw [Nat.succ_eq_add_one] at this; omega
  have hhi : 1 ≤ nodes.val → 2^(r.val+1) ≤ 2 * nodes.val := by
    intro h0
    have := Nat.pow_log_le_self 2 (x := nodes.val) (by omega)
    rw [h3 (by omega)]; rw [Nat.pow_succ]; omega
  hax_mvcgen
  all_goals (try simp_all [U32.size, UScalarTy.U32_numBits_eq, U32.numBits, Nat.shiftLeft_eq])
  all_goals (first | omega | scalar_tac)

@[spec] theorem binary_tree.array_representation.treemath.TreeSize.new.pf
  (nodes : Std.U32)
  (h : nodes.val < 2147483648) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.TreeSize.new nodes
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have := TreeSize_new_spec nodes h
  obtain ⟨r, hr, -⟩ := triple_iff_exists_ok.mp this
  exact triple_iff_exists_ok.mpr ⟨r, hr, trivial⟩

@[spec] theorem binary_tree.array_representation.treemath.is_node_in_tree.pf
  (node_index : binary_tree.array_representation.treemath.TreeNodeIndex)
  (size : binary_tree.array_representation.treemath.TreeSize) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.is_node_in_tree node_index size
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have := binary_tree.array_representation.treemath.is_node_in_tree.spec.proof node_index size
  obtain ⟨r, hr, -⟩ := triple_iff_exists_ok.mp this
  exact triple_iff_exists_ok.mpr ⟨r, hr, trivial⟩

end openmls
