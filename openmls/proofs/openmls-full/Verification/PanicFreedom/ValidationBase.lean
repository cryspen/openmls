/- shared lemmas and tactics of the validation proofs (`Validation*.lean`, `Top.lean`).

* totality of the concrete `Eq` / `Ord` instances the validation code uses (proved, not assumed);
* `IterFin` / `Keeps` facts (`Std/Finite.lean`) for the proposal-queue and tree iterators the
  validation functions consume (`queued_proposals`, `add_proposals`, ..., `full_leaves`);
* the tactics `d_total`, `d_res`, `d_unfold_cmp`, `d_log` used to close the side goals of
  `hax_mvcgen` (and `d_vc` of `ValidationClosures.lean`). -/
import OpenmlsFull.Verification.PanicFreedom.TreeWF
import OpenmlsFull.Verification.PanicFreedom.DataCapsProp
import OpenmlsFull.Verification.PanicFreedom.DataLeafVal
import OpenmlsFull.Verification.PanicFreedom.DataSize
import OpenmlsFull.Verification.PanicFreedom.DataLeaf
import OpenmlsFull.Verification.PanicFreedom.CodecSizeProposals
import OpenmlsFull.Verification.PanicFreedom.TreeFree
import OpenmlsFull.Verification.PanicFreedom.TreeGroup
import OpenmlsFull.Verification.PanicFreedom.ProposalsProposalStore
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
set_option linter.unusedSimpArgs false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000
namespace openmls

/-! ## Instance totality of the concrete `Eq` / `Borrow` instances (proved, not assumed) -/

theorem spk_eq_total :
    EqTotal (core.Shared0A.Insts.CoreCmpEq ciphersuite.signature.SignaturePublicKey.Insts.CoreCmpEq) :=
  fun a b => ok_of_pf (ciphersuite.signature.SignaturePublicKey.Insts.CoreCmpPartialEqSignaturePublicKey.eq.pf a b)

theorem leafNodeIndex_eq_total :
    EqTotal binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpEq := fun a b =>
  ok_of_pf (Aeneas.Std.triple_iff_exists_ok.2 (by
    obtain ⟨r, h1, -⟩ := Aeneas.Std.triple_iff_exists_ok.1
      (binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpPartialEqLeafNodeIndex.eq.pf_trivial a b)
    exact ⟨r, h1, trivial⟩))

theorem psk_ord_total : OrdTotal schedule.psk.PreSharedKeyId.Insts.CoreCmpOrd :=
  fun a b => ok_of_pf (schedule.psk.PreSharedKeyId.Insts.CoreCmpOrd.cmp.pf a b)

theorem cloned_intersection_proposalType_yields
    (it : core.iter.adapters.cloned.Cloned (std.collections.hash.set.Intersection
      messages.proposals.ProposalType std.hash.random.RandomState alloc.alloc.Global)) :
    ∃ l, Yields (core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator
      (std.collections.hash.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT
        alloc.alloc.Global messages.proposals.ProposalType.Insts.CoreCmpEq
        messages.proposals.ProposalType.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher)
      messages.proposals.ProposalType.Insts.CoreCloneClone) it l :=
  ⟨_, cloned_yields _ _ id (fun x => rfl) it.iter.items it.iter
    (hashSet_intersection_yields _ _ _ it.iter.items)⟩

/-! ## The proposal queue iterators -/

theorem queued_proposals_closure_total (q : group.mls_group.proposal_store.ProposalQueue)
    (l : List ciphersuite.hash_ref.HashReference) :
    TotalOn group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal
      q l := by
  intro x _
  obtain ⟨r, hr⟩ := ok_of_pf (group.mls_group.proposal_store.ProposalQueue.get.pf q x)
  exact ⟨r, by simp [core.ops.function.FnMut.call_mut,
    group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal,
    group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal.call_mut, hr]⟩

/-- The iterator instance of `ProposalQueue::queued_proposals`. -/
abbrev QueuedIterInst :=
  core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      ciphersuite.hash_ref.HashReference)
    group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal

@[spec high] theorem queued_proposals.yields (q : group.mls_group.proposal_store.ProposalQueue) :
    ⦃ ⌜ True ⌝ ⦄ group.mls_group.proposal_store.ProposalQueue.impl.queued_proposals q
    ⦃ ⇓ it => ⌜ IterFin QueuedIterInst it ⌝ ⦄ := by
  obtain ⟨it, hit, hy⟩ := yields_slice_iter (q.proposal_references : Slice _).val
    (q.proposal_references : Slice _) rfl
  obtain ⟨l', hl', hy'⟩ := yields_filterMap_total _ _ q _ it hy (queued_proposals_closure_total q _)
  apply Aeneas.Std.triple_iff_exists_ok.2
  refine ⟨_, ?_, l', hy', by have := (q.proposal_references : Slice _).property; omega⟩
  simp only [group.mls_group.proposal_store.ProposalQueue.impl.queued_proposals,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice, hit, bind_ok,
    iterator_filter_map_default_eq]
  simp [rust_primitives.sequence.seq_to_slice, hit]


theorem add_proposals_closure_keeps (c : group.mls_group.proposal_store.ProposalQueue.add_proposals.closure) :
    Keeps group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedAddProposal c :=
  Keeps.of_triple fun x => by
    unfold group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedAddProposal
    unfold group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedAddProposal.call_mut
    hax_mvcgen

theorem fin_queued (it : core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference)
      group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) : IterFin QueuedIterInst it := by
  exact fin_filterMap it (fin_slice_iter _) (fun x => queued_proposals_closure_total it.f [x] x (by simp))

abbrev AddIterInst :=
  core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator QueuedIterInst group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedAddProposal

theorem fin_add (it : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap
      (core.slice.iter.Iter ciphersuite.hash_ref.HashReference)
      group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.add_proposals.closure) :
    IterFin AddIterInst it :=
  fin_filterMap it (fin_queued _) (add_proposals_closure_keeps _)

@[spec high] theorem add_proposals.yields (q : group.mls_group.proposal_store.ProposalQueue) :
    ⦃ ⌜ True ⌝ ⦄ group.mls_group.proposal_store.ProposalQueue.add_proposals q ⦃ ⇓ it => ⌜ IterFin AddIterInst it ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.add_proposals
  hax_mvcgen
  exact fin_add _

theorem remove_proposals_closure_keeps (c : group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure) : Keeps group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedRemoveProposal c :=
  Keeps.of_triple fun x => by
    unfold group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedRemoveProposal
    unfold group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedRemoveProposal.call_mut
    hax_mvcgen

abbrev RemoveIterInst :=
  core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator QueuedIterInst group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedRemoveProposal

theorem fin_remove (it : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap
      (core.slice.iter.Iter ciphersuite.hash_ref.HashReference)
      group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure) :
    IterFin RemoveIterInst it :=
  fin_filterMap it (fin_queued _) (remove_proposals_closure_keeps _)

@[spec high] theorem remove_proposals.yields (q : group.mls_group.proposal_store.ProposalQueue) :
    ⦃ ⌜ True ⌝ ⦄ group.mls_group.proposal_store.ProposalQueue.remove_proposals q ⦃ ⇓ it => ⌜ IterFin RemoveIterInst it ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.remove_proposals
  hax_mvcgen
  exact fin_remove _

theorem update_proposals_closure_keeps (c : group.mls_group.proposal_store.ProposalQueue.update_proposals.closure) : Keeps group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedUpdateProposal c :=
  Keeps.of_triple fun x => by
    unfold group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedUpdateProposal
    unfold group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedUpdateProposal.call_mut
    hax_mvcgen

abbrev UpdateIterInst :=
  core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator QueuedIterInst group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedUpdateProposal

theorem fin_update (it : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap
      (core.slice.iter.Iter ciphersuite.hash_ref.HashReference)
      group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.update_proposals.closure) :
    IterFin UpdateIterInst it :=
  fin_filterMap it (fin_queued _) (update_proposals_closure_keeps _)

@[spec high] theorem update_proposals.yields (q : group.mls_group.proposal_store.ProposalQueue) :
    ⦃ ⌜ True ⌝ ⦄ group.mls_group.proposal_store.ProposalQueue.update_proposals q ⦃ ⇓ it => ⌜ IterFin UpdateIterInst it ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.update_proposals
  hax_mvcgen
  exact fin_update _

theorem psk_proposals_closure_keeps (c : group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure) : Keeps group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedPskProposal c :=
  Keeps.of_triple fun x => by
    unfold group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedPskProposal
    unfold group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedPskProposal.call_mut
    hax_mvcgen

abbrev PskIterInst :=
  core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator QueuedIterInst group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedPskProposal

theorem fin_psk (it : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap
      (core.slice.iter.Iter ciphersuite.hash_ref.HashReference)
      group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure) :
    IterFin PskIterInst it :=
  fin_filterMap it (fin_queued _) (psk_proposals_closure_keeps _)

@[spec high] theorem psk_proposals.yields (q : group.mls_group.proposal_store.ProposalQueue) :
    ⦃ ⌜ True ⌝ ⦄ group.mls_group.proposal_store.ProposalQueue.psk_proposals q ⦃ ⇓ it => ⌜ IterFin PskIterInst it ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.psk_proposals
  hax_mvcgen
  exact fin_psk _

/-! ### `filtered_by_type` -/

theorem filtered_by_type_closure_keeps (c : group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure) : Keeps group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0HashReferenceBool c :=
  Keeps.of_triple fun x => by
    unfold group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0HashReferenceBool
    unfold group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0HashReferenceBool.call_mut
    hax_mvcgen
    all_goals first
      | exact ⟨blanket_borrow_total _, HashReference.eqTotal⟩

theorem filtered_by_type_closure_1_keeps (c : group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1) : Keeps group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal c :=
  Keeps.of_triple fun x => by
    unfold group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal
    unfold group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal.call_mut
    hax_mvcgen

abbrev FilteredIterInst :=
  core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator
    (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0HashReferenceBool)
    group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal

theorem fin_filtered (it : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter.Filter
      (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure)
      group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1) : IterFin FilteredIterInst it :=
  fin_filterMap it (fin_filter _ (fin_slice_iter _) (filtered_by_type_closure_keeps _))
    (filtered_by_type_closure_1_keeps _)

/-- `filtered_by_type` yields a list whose length fits a `usize` (it is at most the number of
proposal references). -/
@[spec high] theorem filtered_by_type.yields (q : group.mls_group.proposal_store.ProposalQueue) (pt : messages.proposals.ProposalType) :
    ⦃ ⌜ True ⌝ ⦄ group.mls_group.proposal_store.ProposalQueue.filtered_by_type q pt
    ⦃ ⇓ it => ⌜ IterFin FilteredIterInst it ⌝ ⦄ := by
  obtain ⟨it, hit, hy⟩ := yields_slice_iter (q.proposal_references : Slice _).val
    (q.proposal_references : Slice _) rfl
  obtain ⟨l1, hl1, hy1⟩ := yields_filter_total _ _ (q, pt) _ it hy
    ((filtered_by_type_closure_keeps _).totalOn _)
  obtain ⟨l2, hl2, hy2⟩ := yields_filterMap_total _ _ q _ _ hy1
    ((filtered_by_type_closure_1_keeps _).totalOn _)
  apply Aeneas.Std.triple_iff_exists_ok.2
  refine ⟨_, ?_, l2, hy2, ?_⟩
  · simp only [group.mls_group.proposal_store.ProposalQueue.filtered_by_type,
      alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
      rust_primitives.sequence.seq_to_slice, core.iter.traits.iterator.Iterator.filter.default,
      core.iter.adapters.filter.Filter.new, core.iter.traits.iterator.Iterator.filter_map.default,
      core.iter.adapters.filter_map.FilterMap.new]
    simp only [hit, bind_ok]
    rfl
  · have := (q.proposal_references : Slice _).property
    omega

/-- The iterator of the `validate_group_context_extensions_proposal` loop. -/
abbrev GceIterInst :=
  core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item
    FilteredIterInst

/-! ### Leaves of the tree -/

theorem leaves_closure_keeps (c : binary_tree.array_representation.tree.ABinaryTree.leaves.closure
      treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode) :
    Keeps (binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncLeafNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncParentNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault) c :=
  Keeps.of_triple fun x => by
    unfold binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L
    unfold binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L.call_mut
    hax_mvcgen

theorem full_leaves_closure_keeps (c : treesync.TreeSync.full_leaves.closure) : Keeps treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode c :=
  Keeps.of_triple fun x => by
    unfold treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode
    unfold treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_mut
    hax_mvcgen

abbrev LeavesIterInst :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT treesync.treesync_node.TreeSyncLeafNode))
    (binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncLeafNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncParentNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault)

abbrev FullLeavesIterInst :=
  core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator LeavesIterInst treesync.TreeSync.full_leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode

theorem leaves.yields (t : binary_tree.array_representation.tree.ABinaryTree
      treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode) :
    ⦃ ⌜ True ⌝ ⦄ binary_tree.array_representation.tree.ABinaryTree.leaves treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncLeafNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncParentNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault t
    ⦃ ⇓ it => ⌜ IterFin LeavesIterInst it ⌝ ⦄ := by
  obtain ⟨it, hit, hy⟩ := yields_slice_iter (t.leaf_nodes : Slice _).val (t.leaf_nodes : Slice _) rfl
  apply Aeneas.Std.triple_iff_exists_ok.2
  refine ⟨⟨⟨it, 0#usize⟩, ()⟩, ?_, ?_⟩
  · simp [binary_tree.array_representation.tree.ABinaryTree.leaves,
      alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
      rust_primitives.sequence.seq_to_slice, hit, iterator_enumerate_default_eq,
      iterator_map_default_eq]
  · refine fin_map _ (fin_enumerate it 0#usize _ hy ?_) (leaves_closure_keeps _)
    have := (t.leaf_nodes : Slice _).property
    simp at this ⊢

@[spec high] theorem full_leaves.yields (ts : treesync.TreeSync) :
    ⦃ ⌜ True ⌝ ⦄ treesync.TreeSync.full_leaves ts ⦃ ⇓ it => ⌜ IterFin FullLeavesIterInst it ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaves
  -- `leaves.yields` by hand: `hax_mvcgen` would pick the plain `ABinaryTree.leaves.pf` instead
  obtain ⟨m, hm, hfin⟩ := Aeneas.Std.triple_iff_exists_ok.1 (leaves.yields ts.tree)
  rw [hm]
  hax_mvcgen
  subst_vars
  exact fin_filterMap _ hfin (full_leaves_closure_keeps _)

theorem full_leaf_members_closure_keeps (c : treesync.TreeSync.full_leaf_members.closure) :
    Keeps treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode c :=
  Keeps.of_triple fun x => by
    unfold treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode
    unfold treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode.call_mut
    hax_mvcgen

theorem full_leaf_members_closure_1_keeps (c : treesync.TreeSync.full_leaf_members.closure_1) :
    Keeps treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeMember c :=
  Keeps.of_triple fun x => by
    unfold treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeMember
    unfold treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeMember.call_mut
    hax_mvcgen

abbrev MembersIterInst :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator LeavesIterInst treesync.TreeSync.full_leaf_members.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0TreeSyncLeafNodeOptionPairLeafNodeIndexShared1LeafNode)
    treesync.TreeSync.full_leaf_members.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeMember

@[spec high] theorem full_leaf_members.yields (ts : treesync.TreeSync) :
    ⦃ ⌜ True ⌝ ⦄ treesync.TreeSync.full_leaf_members ts ⦃ ⇓ it => ⌜ IterFin MembersIterInst it ⌝ ⦄ := by
  unfold treesync.TreeSync.full_leaf_members
  obtain ⟨m, hm, hfin⟩ := Aeneas.Std.triple_iff_exists_ok.1 (leaves.yields ts.tree)
  rw [hm]
  hax_mvcgen
  subst_vars
  exact fin_map _ (fin_filterMap _ hfin (full_leaf_members_closure_keeps _))
    (full_leaf_members_closure_1_keeps _)

/-- One side condition of the collection specs: totality of a concrete instance. -/
macro "d_total_atom" : tactic => `(tactic| first
  | exact blanket_borrow_total _
  | exact shared0T_borrow_total _
  | exact HashReference.eqTotal
  | exact spk_eq_total
  | exact ProposalType.eqTotal
  | exact leafNodeIndex_eq_total
  | exact psk_ord_total
  | exact vecU8_eq_total
  | exact yields_copied_slice _ _
  | exact cloned_intersection_proposalType_yields _
  | trivial)

/-- Side conditions of the collection specs: totality of the concrete instances. -/
macro "d_total" : tactic => `(tactic| (repeat' (first | apply And.intro | d_total_atom)))

/-- The residual of a `Break` of `tryCF` (TlsCodec's `branch_tryCF_spec`) is an `Err`. -/
theorem tryCF_break {T E : Type _} {x : core.result.Result T E}
    {res : core.result.Result core.convert.Infallible E}
    (h : core.ops.control_flow.ControlFlow.Break res = tls_codec.tryCF x) :
    ∃ e, res = core.result.Result.Err e := by
  cases x <;> simp [tls_codec.tryCF] at h; exact ⟨_, h⟩

/-- The `Break` VC of `?` (`from_residual`): the residual is an `Err` (the `branch` equation is
the last hypothesis), then the error conversion. -/
macro "d_res" : tactic => `(tactic| (
  rename_i h
  first
    | (cases h; exact ⟨_, rfl, by hax_mvcgen⟩)
    | (obtain ⟨_, rfl⟩ := tryCF_break h; exact ⟨_, rfl, by hax_mvcgen⟩)
    | (revert h
       split <;> intro h <;> cases h
       exact ⟨_, rfl, by hax_mvcgen⟩)))

/-- Unfold the comparison defaults (their `@[spec]`s take a schematic post that the panic-freedom
VCs cannot use): `mvcgen` then sees the `eq` / `partial_cmp` call. -/
macro "d_unfold_cmp" : tactic => `(tactic| try simp only [core.cmp.PartialEq.ne.default,
  core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.gt.default,
  core.cmp.PartialOrd.ge.default, core.Shared1A.Insts.CoreCmpPartialEqShared0B.ne,
  core.Shared1A.Insts.CoreCmpPartialEqShared0B.eq, group.GroupId.Insts.CoreCmpPartialEqGroupId,
  core.result.Result.map_err, core.result.Result.map, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
  core.option.Option.map, core.option.Option.and_then])

/-- T2 (logging off, `DepsModels.lean`): the `log::error!` guards `Level::Error <= STATIC_MAX_LEVEL`
evaluate to `false` (`STATIC_MAX_LEVEL = Off`), so the formatting code behind them is dead. -/
macro "d_log" : tactic => `(tactic| try simp only [log.STATIC_MAX_LEVEL,
  log.Level.Insts.CoreCmpPartialOrdLevelFilter, log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
  log.Level.rank, log.LevelFilter.rank, bind_ok, Nat.lt_irrefl, Nat.not_lt_zero,
  Nat.one_ne_zero, ite_false, reduceIte])

end openmls
