/- `ABinaryTree` / `AbDiff` / `TreeSync` lookups and leaf iterations,
`SortedIter`, `TreeSync::free_leaf_index`, `PublicGroup::leftmost_free_index`. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.TreeWF
import OpenmlsFull.Verification.PanicFreedom.TreeBasic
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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace openmls

-- Higher priority than the contract-shaped spec `TreeSize.new.spec.proof`.
@[spec high] theorem TreeSize_new_spec' (nodes : Std.U32) :
  ⦃ ⌜ nodes.val < 2147483648 ⌝ ⦄
  binary_tree.array_representation.treemath.TreeSize.new nodes
  ⦃ ⇓ r => ⌜ 0 < r.val ∧ nodes.val ≤ r.val ∧ (1 ≤ nodes.val → r.val ≤ 2 * nodes.val - 1) ⌝ ⦄ :=
  RustM.triple_of_pre (TreeSize_new_spec nodes)

/-! ## `ABinaryTree` (tree.rs) -/


/-- `tree_size` of a well-formed tree: a full tree size (`TreeSize::new` of the node count). -/
@[spec] theorem ABinaryTree_tree_size_spec {L : Type _} {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L) (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L) (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1) (coredefaultDefaultInst1 : core.default.Default P1)
  (self : binary_tree.array_representation.tree.ABinaryTree L P1) :
  ⦃ ⌜ ABinaryTree.WF self ⌝ ⦄
  binary_tree.array_representation.tree.ABinaryTree.tree_size corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self
  ⦃ ⇓ r => ⌜ 0 < r.val ∧ self.leaf_nodes.length + self.parent_nodes.length ≤ r.val ∧
      r.val ≤ 2 * (self.leaf_nodes.length + self.parent_nodes.length) - 1 ⌝ ⦄ := by
  apply SPred.pure_elim'; intro hwf
  have h1 := hwf.size_le; have h2 := hwf.leaves_eq
  simp only [MAX_TREE_SIZE_val] at h1
  unfold binary_tree.array_representation.tree.ABinaryTree.tree_size
  hax_mvcgen
  all_goals (try simp_all [Slice.len])
  all_goals (try scalar_tac)

@[spec] theorem binary_tree.array_representation.tree.ABinaryTree.tree_size.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (self : binary_tree.array_representation.tree.ABinaryTree L P1)
  (hwf : ABinaryTree.WF self) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.tree.ABinaryTree.tree_size corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have := ABinaryTree_tree_size_spec corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self
  obtain ⟨r, hr, -⟩ := triple_iff_exists_ok.mp (triple_pre_elim this hwf)
  exact triple_iff_exists_ok.mpr ⟨r, hr, trivial⟩

@[spec] theorem binary_tree.array_representation.tree.ABinaryTree.leaf.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (self : binary_tree.array_representation.tree.ABinaryTree L P1)
  (leaf_index : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.tree.ABinaryTree.leaf corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self leaf_index
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.tree.ABinaryTree.leaf
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.tree.ABinaryTree.leaves.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (self : binary_tree.array_representation.tree.ABinaryTree L P1) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.tree.ABinaryTree.leaves corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.tree.ABinaryTree.leaves
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L.call_mut.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (c : binary_tree.array_representation.tree.ABinaryTree.leaves.closure L P1)
  (tupled_args : (Std.Usize × L)) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L.call_mut corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L.call_mut
  hax_mvcgen

@[spec] theorem treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_mut.pf
  (c : treesync.TreeSync.full_leaves.closure)
  (tupled_args : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_mut
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.diff.raw_leaves.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared0LeafNodeIndexShared1LPairLeafNodeIndexShared2L.call_once.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (c : binary_tree.array_representation.diff.raw_leaves.closure L P1)
  (p : (binary_tree.array_representation.treemath.LeafNodeIndex × L)) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.diff.raw_leaves.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared0LeafNodeIndexShared1LPairLeafNodeIndexShared2L.call_once corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.diff.raw_leaves.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared0LeafNodeIndexShared1LPairLeafNodeIndexShared2L.call_once
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeShared0LPairLeafNodeIndexShared1L.call_once.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (c : binary_tree.array_representation.tree.ABinaryTree.leaves.closure L P1)
  (p : (Std.Usize × L)) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeShared0LPairLeafNodeIndexShared1L.call_once corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeShared0LPairLeafNodeIndexShared1L.call_once
  hax_mvcgen

@[spec] theorem treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_once.pf
  (c : treesync.TreeSync.full_leaves.closure)
  (p : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_once c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_once
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (c : binary_tree.array_representation.diff.raw_leaves.closure_1 L P1)
  (tupled_args : (binary_tree.array_representation.treemath.LeafNodeIndex × L)) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call_mut.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (state : binary_tree.array_representation.diff.raw_leaves.closure_1 L P1)
  (args : (binary_tree.array_representation.treemath.LeafNodeIndex × L)) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call_mut corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 state args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call_mut
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call_once.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (c : binary_tree.array_representation.diff.raw_leaves.closure_1 L P1)
  (p : (binary_tree.array_representation.treemath.LeafNodeIndex × L)) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call_once corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call_once
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.sorted_iter.sorted_iter.pf
  {I : Type _}
  {J : Type _}
  {E : Type _}
  {F : Type _}
  {Clause0_Item : Type _}
  (coreitertraitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (coreitertraitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator J Clause0_Item)
  (corecmpOrdInst : core.cmp.Ord E)
  (coreopsfunctionFnFTupleSharedClause0_ItemEInst : core.ops.function.Fn F Clause0_Item E)
  (a : I)
  (b : J)
  (cmp : F)
  (size : Std.Usize) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.sorted_iter.sorted_iter coreitertraitsiteratorIteratorInst coreitertraitsiteratorIteratorInst1 corecmpOrdInst coreopsfunctionFnFTupleSharedClause0_ItemEInst a b cmp size
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.sorted_iter.sorted_iter
  try simp only [core.iter.traits.iterator.Iterator.peekable, core.iter.traits.iterator.Iterator.peekable.default,
    alloc.collections.btree.map.BTreeMapKVGlobal.new, alloc.collections.btree.map.BTreeMap.iter]
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.diff.AbDiff.Insts.CoreConvertFromSharedAABinaryTree.from.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (tree1 : binary_tree.array_representation.tree.ABinaryTree L P1)
  (hwf : ABinaryTree.WF tree1) (hd : DefaultTotal coredefaultDefaultInst) (hd1 : DefaultTotal coredefaultDefaultInst1) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.diff.AbDiff.Insts.CoreConvertFromSharedAABinaryTree.from corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 tree1
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.diff.AbDiff.Insts.CoreConvertFromSharedAABinaryTree.from
  try simp only [core.iter.traits.iterator.Iterator.peekable, core.iter.traits.iterator.Iterator.peekable.default,
    alloc.collections.btree.map.BTreeMapKVGlobal.new, alloc.collections.btree.map.BTreeMap.iter]
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.tree.ABinaryTree.empty_diff.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (self : binary_tree.array_representation.tree.ABinaryTree L P1)
  (hwf : ABinaryTree.WF self) (hd : DefaultTotal coredefaultDefaultInst) (hd1 : DefaultTotal coredefaultDefaultInst1) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.tree.ABinaryTree.empty_diff corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.tree.ABinaryTree.empty_diff
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.diff.AbDiff.leaf_count.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (self : binary_tree.array_representation.diff.AbDiff L P1) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.diff.AbDiff.leaf_count corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.diff.AbDiff.leaf_count
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.diff.raw_leaves.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (original_tree : binary_tree.array_representation.tree.ABinaryTree L P1)
  (leaf_diff : alloc.collections.btree.map.BTreeMap binary_tree.array_representation.treemath.LeafNodeIndex L alloc.alloc.Global)
  (leaf_count : Std.Usize) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.diff.raw_leaves corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 original_tree leaf_diff leaf_count
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.diff.raw_leaves
  try simp only [core.iter.traits.iterator.Iterator.peekable, core.iter.traits.iterator.Iterator.peekable.default,
    alloc.collections.btree.map.BTreeMapKVGlobal.new, alloc.collections.btree.map.BTreeMap.iter]
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.diff.AbDiff.leaves.pf
  {L : Type _}
  {P1 : Type _}
  (corecloneCloneInst : core.clone.Clone L)
  (corefmtDebugInst : core.fmt.Debug L)
  (coredefaultDefaultInst : core.default.Default L)
  (corecloneCloneInst1 : core.clone.Clone P1)
  (corefmtDebugInst1 : core.fmt.Debug P1)
  (coredefaultDefaultInst1 : core.default.Default P1)
  (self : binary_tree.array_representation.diff.AbDiff L P1) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.diff.AbDiff.leaves corecloneCloneInst corefmtDebugInst coredefaultDefaultInst corecloneCloneInst1 corefmtDebugInst1 coredefaultDefaultInst1 self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.diff.AbDiff.leaves
  hax_mvcgen


end openmls
