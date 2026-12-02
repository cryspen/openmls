/- `TreeSync` lookups, leaf iterators, node clones and defaults. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.TreeWF
import OpenmlsFull.Verification.PanicFreedom.TreeBasic
import OpenmlsFull.Verification.PanicFreedom.TreeLeaves
import OpenmlsFull.Verification.PanicFreedom.DataSimple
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

/-! ## Defaults and clones of the tree nodes (all total, all the identity) -/

theorem TreeSyncLeafNode_default_eq :
    treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault.default = ok { node := none } := by
  simp [treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default]

theorem TreeSyncParentNode_default_eq :
    treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault.default = ok { node := none } := by
  simp [treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default]

theorem TreeSyncLeafNode_defaultTotal :
    DefaultTotal treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault :=
  ⟨_, TreeSyncLeafNode_default_eq⟩

theorem TreeSyncParentNode_defaultTotal :
    DefaultTotal treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault :=
  ⟨_, TreeSyncParentNode_default_eq⟩

theorem UnmergedLeaves_clone_eq (x : treesync.node.parent_node.UnmergedLeaves) :
    treesync.node.parent_node.UnmergedLeaves.Insts.CoreCloneClone.clone x = ok x := by
  unfold treesync.node.parent_node.UnmergedLeaves.Insts.CoreCloneClone.clone
  rw [vec_clone_id _ _ (fun y _ => by
    simp [binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCloneClone,
      binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCloneClone.clone])]
  simp

theorem ParentNode_clone_eq (x : treesync.node.parent_node.ParentNode) :
    treesync.node.parent_node.ParentNode.Insts.CoreCloneClone.clone x = ok x := by
  simp [treesync.node.parent_node.ParentNode.Insts.CoreCloneClone.clone, EncryptionKey.clone_eq,
    vlbytes_clone_eq, UnmergedLeaves_clone_eq]

theorem TreeSyncLeafNode_clone_eq (x : treesync.treesync_node.TreeSyncLeafNode) :
    treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone.clone x = ok x := by
  obtain ⟨o⟩ := x
  cases o <;> simp [treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone.clone,
    core.option.Option.Insts.CoreCloneClone.clone, treesync.node.leaf_node.LeafNode.Insts.CoreCloneClone,
    LeafNode.clone_ok]

theorem TreeSyncParentNode_clone_eq (x : treesync.treesync_node.TreeSyncParentNode) :
    treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone.clone x = ok x := by
  obtain ⟨o⟩ := x
  cases o <;> simp [treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone.clone,
    core.option.Option.Insts.CoreCloneClone.clone, treesync.node.parent_node.ParentNode.Insts.CoreCloneClone,
    ParentNode_clone_eq]

@[spec] theorem treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault.default.pf :
  ⦃ ⌜ True ⌝ ⦄
  treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault.default
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  exact triple_iff_exists_ok.mpr ⟨_, TreeSyncLeafNode_default_eq, trivial⟩


@[spec] theorem treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault.default.pf :
  ⦃ ⌜ True ⌝ ⦄
  treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault.default
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  exact triple_iff_exists_ok.mpr ⟨_, TreeSyncParentNode_default_eq, trivial⟩

@[spec] theorem treesync.node.parent_node.UnmergedLeaves.Insts.CoreCloneClone.clone.pf
  (self : treesync.node.parent_node.UnmergedLeaves) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.parent_node.UnmergedLeaves.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  exact triple_iff_exists_ok.mpr ⟨_, UnmergedLeaves_clone_eq self, trivial⟩


@[spec] theorem treesync.node.parent_node.ParentNode.Insts.CoreCloneClone.clone.pf
  (self : treesync.node.parent_node.ParentNode) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.parent_node.ParentNode.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  exact triple_iff_exists_ok.mpr ⟨_, ParentNode_clone_eq self, trivial⟩


@[spec] theorem treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone.clone.pf
  (self : treesync.treesync_node.TreeSyncParentNode) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  exact triple_iff_exists_ok.mpr ⟨_, TreeSyncParentNode_clone_eq self, trivial⟩



@[spec] theorem treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone.clone.pf
  (self : treesync.treesync_node.TreeSyncLeafNode) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  exact triple_iff_exists_ok.mpr ⟨_, TreeSyncLeafNode_clone_eq self, trivial⟩


@[spec] theorem treesync.TreeSync.leaf.pf
  (self : treesync.TreeSync)
  (leaf_index : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.leaf self leaf_index
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.leaf
  hax_mvcgen


@[spec] theorem treesync.TreeSync.full_leaves.pf
  (self : treesync.TreeSync) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.full_leaves self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaves
  hax_mvcgen


@[spec] theorem treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_mut.pf
  (c : treesync.TreeSync.full_leaf_members.closure)
  (tupled_args : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_mut
  hax_mvcgen


@[spec] theorem treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_once.pf
  (c : treesync.TreeSync.full_leaf_members.closure)
  (p : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_once c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_once
  hax_mvcgen


@[spec] theorem treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeMember.call_mut.pf
  (c : treesync.TreeSync.full_leaf_members.closure_1)
  (tupled_args : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeMember.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeMember.call_mut
  hax_mvcgen


@[spec] theorem treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0LeafNodeMember.call_once.pf
  (c : treesync.TreeSync.full_leaf_members.closure_1)
  (p : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0LeafNodeMember.call_once c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0LeafNodeMember.call_once
  hax_mvcgen


@[spec] theorem treesync.TreeSync.full_leaf_members.pf
  (self : treesync.TreeSync) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.full_leaf_members self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaf_members
  hax_mvcgen


@[spec] theorem treesync.diff.TreeSyncDiff.Insts.CoreConvertFromSharedATreeSync.from.pf
  (tree_sync : treesync.TreeSync)
  (hwf : TreeSync.WF tree_sync) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.diff.TreeSyncDiff.Insts.CoreConvertFromSharedATreeSync.from tree_sync
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.diff.TreeSyncDiff.Insts.CoreConvertFromSharedATreeSync.from
  hax_mvcgen
  all_goals first | exact hwf | exact TreeSyncLeafNode_defaultTotal | exact TreeSyncParentNode_defaultTotal


@[spec] theorem treesync.TreeSync.empty_diff.pf
  (self : treesync.TreeSync)
  (hwf : TreeSync.WF self) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.empty_diff self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.empty_diff
  hax_mvcgen


@[spec] theorem treesync.TreeSync.is_leaf_in_tree.pf
  (self : treesync.TreeSync)
  (leaf_index : binary_tree.array_representation.treemath.LeafNodeIndex)
  (hwf : TreeSync.WF self) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.is_leaf_in_tree self leaf_index
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.is_leaf_in_tree
  hax_mvcgen



end openmls
