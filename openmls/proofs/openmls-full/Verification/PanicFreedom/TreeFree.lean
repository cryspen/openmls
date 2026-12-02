/- `SortedIter` (the merge of the diff's leaves with the tree's),
`TreeSync::free_leaf_index` (a loop over it) and `PublicGroup::leftmost_free_index`.

Method: `PeekYields inst p l` (`Std/Finite.lean`) says that the `Peekable` state `p` yields `l` (`Yields`
extended to the peeked item). `SortedIter::next` keeps it on
both sides, increments its counter when it yields an item and never goes past its `size`: the loop
of `free_leaf_index` terminates (measure `size - counter`) and its `u32` leaf counter (equal to the
`SortedIter` counter) stays below `TreeSize::leaf_count(size) + 1 ≤ 2^31`. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.TreeWF
import OpenmlsFull.Verification.PanicFreedom.TreeBasic
import OpenmlsFull.Verification.PanicFreedom.TreeLeaves
import OpenmlsFull.Verification.PanicFreedom.DataSimple
import OpenmlsFull.Verification.PanicFreedom.TreeSync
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

/-! ## `SortedIter::next` -/

section SortedIter
variable {I J E F Item : Type _}

/-- Invariant of a `SortedIter` state: both sides yield finite lists, the counter is at most the
size. (`sorted_iter` establishes it from iterators that yield lists, counter `0`.) -/
def SortedIterInv (instA : core.iter.traits.iterator.Iterator I Item)
    (instB : core.iter.traits.iterator.Iterator J Item)
    (s : binary_tree.array_representation.sorted_iter.SortedIter I J E F Item) : Prop :=
  (∃ la, PeekYields instA s.a la) ∧ (∃ lb, PeekYields instB s.b lb) ∧ s.counter.val ≤ s.size.val

theorem sortedIter_next_ok (instA : core.iter.traits.iterator.Iterator I Item)
    (instB : core.iter.traits.iterator.Iterator J Item) (ordI : core.cmp.Ord E)
    (fnI : core.ops.function.Fn F Item E)
    (s : binary_tree.array_representation.sorted_iter.SortedIter I J E F Item)
    (hinv : SortedIterInv instA instB s)
    (hF : ∀ x, ∃ e, fnI.call s.cmp x = ok e) (hO : ∀ a b, ∃ o, ordI.cmp a b = ok o) :
    ∃ o s', binary_tree.array_representation.sorted_iter.SortedIter.Insts.CoreIterTraitsIteratorIterator.next
        instA instB ordI fnI s = ok (o, s') ∧ SortedIterInv instA instB s' ∧
      s'.cmp = s.cmp ∧ s'.size = s.size ∧ (o ≠ none → s'.counter.val = s.counter.val + 1) := by
  obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩, hc⟩ := hinv
  unfold binary_tree.array_representation.sorted_iter.SortedIter.Insts.CoreIterTraitsIteratorIterator.next
  by_cases hcs : s.counter = s.size
  · refine ⟨none, s, by simp [hcs], ⟨⟨la, ha⟩, ⟨lb, hb⟩, hc⟩, rfl, rfl, by simp⟩
  have hlt : s.counter.val < s.size.val := by
    have : s.counter.val ≠ s.size.val := fun h => hcs (UScalar.eq_of_val_eq h)
    omega
  obtain ⟨c', hc', hc'v⟩ := usize_add_one_ok s.counter (by have := s.size.hBounds; scalar_tac)
  obtain ⟨pa, hpa, hpak, hya⟩ := ha.peek
  obtain ⟨pb, hpb, hpbk, hyb⟩ := hb.peek
  simp only [hcs, ite_false, hc', hpa, hpb, bind_ok]
  cases la with
  | nil =>
    cases lb with
    | nil =>
      refine ⟨none, { s with a := pa, b := pb, counter := c' }, by simp, ⟨⟨[], hya⟩, ⟨[], hyb⟩, by simp; omega⟩, rfl, rfl, by simp⟩
    | cons y ys =>
      obtain ⟨pb', hn, hyb'⟩ := hyb.next_peeked (by simpa using hpbk)
      refine ⟨some y, { s with a := pa, b := pb', counter := c' }, by simp [hn], ⟨⟨[], hya⟩, ⟨ys, hyb'⟩, by simp; omega⟩, rfl, rfl, by simp [hc'v]⟩
  | cons x xs =>
    cases lb with
    | nil =>
      obtain ⟨pa', hn, hya'⟩ := hya.next_peeked (by simpa using hpak)
      refine ⟨some x, { s with a := pa', b := pb, counter := c' }, by simp [hn], ⟨⟨xs, hya'⟩, ⟨[], hyb⟩, by simp; omega⟩, rfl, rfl, by simp [hc'v]⟩
    | cons y ys =>
      obtain ⟨ex, hex⟩ := hF x
      obtain ⟨ey, hey⟩ := hF y
      obtain ⟨o, ho⟩ := hO ex ey
      obtain ⟨pa', hna, hya'⟩ := hya.next_peeked (by simpa using hpak)
      obtain ⟨pb', hnb, hyb'⟩ := hyb.next_peeked (by simpa using hpbk)
      cases o with
      | Less =>
        refine ⟨some x, { s with a := pa', b := pb, counter := c' }, by simp [hex, hey, ho, hna], ⟨⟨xs, hya'⟩, ⟨y :: ys, hyb⟩, by simp; omega⟩, rfl, rfl, by simp [hc'v]⟩
      | Equal =>
        refine ⟨some x, { s with a := pa', b := pb', counter := c' }, by simp [hex, hey, ho, hna, hnb], ⟨⟨xs, hya'⟩, ⟨ys, hyb'⟩, by simp; omega⟩, rfl, rfl, by simp [hc'v]⟩
      | Greater =>
        refine ⟨some y, { s with a := pa, b := pb', counter := c' }, by simp [hex, hey, ho, hnb], ⟨⟨x :: xs, hya⟩, ⟨ys, hyb'⟩, by simp; omega⟩, rfl, rfl, by simp [hc'v]⟩

end SortedIter

/-! ## `TreeSyncDiff::free_leaf_index` -/

/-- The `next` of the diff side of the leaf `SortedIter` (`raw_leaves`). -/
abbrev FL_instA :=
  core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
        binary_tree.array_representation.treemath.LeafNodeIndex treesync.treesync_node.TreeSyncLeafNode)
      (binary_tree.array_representation.diff.raw_leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0LeafNodeIndexShared1LPairLeafNodeIndexShared2L
        treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncLeafNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncParentNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault))

/-- The `next` of the tree side of the leaf `SortedIter`. -/
abbrev FL_instB :=
  core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT treesync.treesync_node.TreeSyncLeafNode))
      (binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L
        treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncLeafNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncParentNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault))

abbrev FL_fn :=
  binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex
    treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncLeafNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncParentNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault

/-- Invariant of the loop of `free_leaf_index`: the `SortedIter` invariant, the `u32` leaf counter
is the iterator's counter, and the iterator size is at most `2^31` (a `TreeSize::leaf_count`). -/
def FreeLoopInv (lc : Std.U32) (it : binary_tree.array_representation.sorted_iter.SortedIter
    (core.iter.adapters.peekable.Peekable (core.iter.adapters.map.Map
      (alloc.collections.btree.map.Iter binary_tree.array_representation.treemath.LeafNodeIndex
        treesync.treesync_node.TreeSyncLeafNode)
      (binary_tree.array_representation.diff.raw_leaves.closure treesync.treesync_node.TreeSyncLeafNode
        treesync.treesync_node.TreeSyncParentNode))
      (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode))
    (core.iter.adapters.peekable.Peekable (core.iter.adapters.map.Map
      (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter treesync.treesync_node.TreeSyncLeafNode))
      (binary_tree.array_representation.tree.ABinaryTree.leaves.closure treesync.treesync_node.TreeSyncLeafNode
        treesync.treesync_node.TreeSyncParentNode))
      (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode))
    binary_tree.array_representation.treemath.LeafNodeIndex
    (binary_tree.array_representation.diff.raw_leaves.closure_1 treesync.treesync_node.TreeSyncLeafNode
      treesync.treesync_node.TreeSyncParentNode)
    (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode)) :
    Prop :=
  SortedIterInv FL_instA FL_instB it ∧ lc.val = it.counter.val ∧ it.size.val ≤ 2147483648

theorem FL_fn_total (c) (x) : ∃ e, FL_fn.call c x = ok e :=
  ⟨x.1, by obtain ⟨a, b⟩ := x; simp [binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex,
    binary_tree.array_representation.diff.raw_leaves.closure_1.Insts.CoreOpsFunctionFnTupleShared0PairLeafNodeIndexShared1LLeafNodeIndex.call]⟩

theorem LeafNodeIndex_ord_total (a b) :
    ∃ o, binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd.cmp a b = ok o :=
  LeafNodeIndex_OrdBy.total a b

theorem free_leaf_index_loop_unfold (lc : Std.U32) (it) :
    treesync.diff.TreeSyncDiff.free_leaf_index_loop lc it =
      (treesync.diff.TreeSyncDiff.free_leaf_index_loop.body lc it >>= fun r => match r with
        | ControlFlow.cont (a, b) => treesync.diff.TreeSyncDiff.free_leaf_index_loop a b
        | ControlFlow.done x => ok x) := by
  conv => lhs; unfold treesync.diff.TreeSyncDiff.free_leaf_index_loop
  rw [loop_unfold]
  dsimp only
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

theorem free_leaf_index_loop_ok : ∀ (n : Nat) (lc : Std.U32) it,
    it.size.val - it.counter.val = n → FreeLoopInv lc it →
    ∃ r, treesync.diff.TreeSyncDiff.free_leaf_index_loop lc it = ok r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lc it hn ⟨hinv, hlc, hsz⟩
  obtain ⟨o, it', hnext, hinv', hcmp, hsize, hcnt⟩ :=
    sortedIter_next_ok FL_instA FL_instB binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd
      FL_fn it hinv (FL_fn_total _) LeafNodeIndex_ord_total
  rw [free_leaf_index_loop_unfold]
  unfold treesync.diff.TreeSyncDiff.free_leaf_index_loop.body
  erw [hnext]
  simp only [bind_ok]
  rcases o with _ | ⟨idx, leaf⟩
  · exact ⟨lc, by simp [binary_tree.array_representation.treemath.LeafNodeIndex.new]⟩
  · have hc1 := hcnt (by simp)
    have hle : it'.counter.val ≤ it'.size.val := hinv'.2.2
    have hsz' : it'.size.val = it.size.val := by rw [hsize]
    simp only [treesync.treesync_node.TreeSyncLeafNode.impl.node, core.option.Option.is_none, bind_ok]
    cases hnode : leaf.node with
    | none => exact ⟨idx, by simp [hnode, core.option.Option.is_some]⟩
    | some ln =>
      obtain ⟨lc1, hlc1, hlc1v⟩ := u32_add_one_ok lc (by scalar_tac)
      obtain ⟨r, hr⟩ := ih (it'.size.val - it'.counter.val) (by omega) lc1 it' rfl
        ⟨hinv', by omega, by rw [hsize]; exact hsz⟩
      refine ⟨r, ?_⟩
      simpa [hnode, core.option.Option.is_some, hlc1] using hr

/-- The leaf `SortedIter` of any diff of the tree satisfies the loop invariant at the start. -/
theorem abDiff_leaves_ok (d : binary_tree.array_representation.diff.AbDiff
    treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode) :
    ∃ si, binary_tree.array_representation.diff.AbDiff.leaves treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncLeafNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone treesync.treesync_node.TreeSyncParentNode.Insts.CoreFmtDebug treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault d = ok si ∧ FreeLoopInv 0#u32 si := by
  obtain ⟨lcnt, hl, hlv⟩ := triple_iff_exists_ok.mp (TreeSize_leaf_count_spec d.size)
  unfold binary_tree.array_representation.diff.AbDiff.leaves binary_tree.array_representation.diff.AbDiff.leaf_count
    binary_tree.array_representation.diff.raw_leaves binary_tree.array_representation.tree.ABinaryTree.leaves
    binary_tree.array_representation.sorted_iter.sorted_iter
  simp only [hl, bind_ok, iterator_map_default_eq, iterator_enumerate_default_eq,
    core.iter.traits.iterator.Iterator.peekable, core.iter.traits.iterator.Iterator.peekable.default,
    alloc.collections.btree.map.BTreeMap.iter, core.slice.Slice.iter, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_from_slice, lift, rust_primitives.sequence.seq_to_slice]
  have hc : (UScalar.cast UScalarTy.Usize lcnt).val = lcnt.val := by scalar_tac
  have hb := d.size.hBounds
  have hsz : (UScalar.cast UScalarTy.Usize lcnt).val ≤ 2147483648 := by
    rw [hc, hlv]; scalar_tac
  refine ⟨_, rfl, ⟨⟨d.leaf_diff.entries.map id, ?_⟩,
    ⟨(enumFromU 0 (d.original_tree.leaf_nodes : Slice _).val).map (fun p => (UScalar.cast .U32 p.1, p.2)), ?_⟩,
    by simp⟩, by simp, hsz⟩
  · -- diff side: the entries of the leaf diff, through the identity closure
    show Yields FL_instA ⟨⟨⟨d.leaf_diff.entries⟩, ()⟩, none⟩ _
    apply peekable_yields
    apply yields_map _ _ () id
    · exact bTreeMap_iter_yields _
    · intro x _
      obtain ⟨k, v⟩ := x
      rfl
  · -- tree side: the enumerated leaves, through `(i, l) ↦ (i as u32, l)`
    show Yields FL_instB ⟨⟨⟨(d.original_tree.leaf_nodes : Slice _), 0#usize⟩, ()⟩, none⟩ _
    apply peekable_yields
    have hy0 := yields_iter_of_val (d.original_tree.leaf_nodes : Slice _).val
      (d.original_tree.leaf_nodes : core.slice.iter.Iter _) rfl
    have hy1 := yields_enumerate _ _ _ 0#usize (by
        have := Slice.length_ineq (d.original_tree.leaf_nodes : Slice _)
        simp [Slice.length] at this ⊢) hy0
    have h0 : (0#usize).val = 0 := rfl
    rw [h0] at hy1
    apply yields_map _ _ () (fun p : Std.Usize × treesync.treesync_node.TreeSyncLeafNode => (UScalar.cast .U32 p.1, p.2)) _ _ hy1
    · intro x _
      obtain ⟨i, l⟩ := x
      simp [binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L,
        binary_tree.array_representation.tree.ABinaryTree.leaves.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0LPairLeafNodeIndexShared1L.call_mut,
        binary_tree.array_representation.treemath.LeafNodeIndex.new, lift]

/-- One iteration of the loop of `free_leaf_index` returns, under the loop invariant. -/
theorem free_leaf_index_loop_body_ok (lc : Std.U32) it (hinv : FreeLoopInv lc it) :
    ∃ r, treesync.diff.TreeSyncDiff.free_leaf_index_loop.body lc it = ok r := by
  obtain ⟨hinv, hlc, hsz⟩ := hinv
  obtain ⟨o, it', hnext, hinv', hcmp, hsize, hcnt⟩ :=
    sortedIter_next_ok FL_instA FL_instB binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd
      FL_fn it hinv (FL_fn_total _) LeafNodeIndex_ord_total
  unfold treesync.diff.TreeSyncDiff.free_leaf_index_loop.body
  erw [hnext]
  simp only [bind_ok]
  rcases o with _ | ⟨idx, leaf⟩
  · exact ⟨ControlFlow.done lc, by simp [binary_tree.array_representation.treemath.LeafNodeIndex.new]⟩
  · have hc1 := hcnt (by simp)
    have hle : it'.counter.val ≤ it'.size.val := hinv'.2.2
    have hsz' : it'.size.val = it.size.val := by rw [hsize]
    cases hnode : leaf.node with
    | none => exact ⟨ControlFlow.done idx, by simp [treesync.treesync_node.TreeSyncLeafNode.impl.node, core.option.Option.is_none, hnode, core.option.Option.is_some]⟩
    | some ln =>
      obtain ⟨lc1, hlc1, hlc1v⟩ := u32_add_one_ok lc (by scalar_tac)
      exact ⟨ControlFlow.cont (lc1, it'), by simp [treesync.treesync_node.TreeSyncLeafNode.impl.node, core.option.Option.is_none, hnode, core.option.Option.is_some, hlc1]⟩

/-! ### Panic freedom -/

@[spec] theorem binary_tree.array_representation.sorted_iter.SortedIter.Insts.CoreIterTraitsIteratorIterator.next.pf
  {I : Type _}
  {J : Type _}
  {E : Type _}
  {F : Type _}
  {Clause0_Item : Type _}
  (coreitertraitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (coreitertraitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator J Clause0_Item)
  (corecmpOrdInst : core.cmp.Ord E)
  (coreopsfunctionFnFTupleShared0Clause0_ItemEInst : core.ops.function.Fn F Clause0_Item E)
  (self : binary_tree.array_representation.sorted_iter.SortedIter I J E F Clause0_Item)
  (hinv : SortedIterInv coreitertraitsiteratorIteratorInst coreitertraitsiteratorIteratorInst1 self)
  (hF : ∀ x, ∃ e, coreopsfunctionFnFTupleShared0Clause0_ItemEInst.call self.cmp x = ok e)
  (hO : ∀ a b, ∃ o, corecmpOrdInst.cmp a b = ok o) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.sorted_iter.SortedIter.Insts.CoreIterTraitsIteratorIterator.next coreitertraitsiteratorIteratorInst coreitertraitsiteratorIteratorInst1 corecmpOrdInst coreopsfunctionFnFTupleShared0Clause0_ItemEInst self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨o, s', h, -⟩ := sortedIter_next_ok _ _ _ _ self hinv hF hO
  exact triple_iff_exists_ok.mpr ⟨_, h, trivial⟩

@[spec] theorem treesync.diff.TreeSyncDiff.free_leaf_index_loop.body.pf
  (leaf_count : Std.U32)
  (iter : binary_tree.array_representation.sorted_iter.SortedIter (core.iter.adapters.peekable.Peekable (core.iter.adapters.map.Map (alloc.collections.btree.map.Iter binary_tree.array_representation.treemath.LeafNodeIndex treesync.treesync_node.TreeSyncLeafNode) (binary_tree.array_representation.diff.raw_leaves.closure treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode)) (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode)) (core.iter.adapters.peekable.Peekable (core.iter.adapters.map.Map (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter treesync.treesync_node.TreeSyncLeafNode)) (binary_tree.array_representation.tree.ABinaryTree.leaves.closure treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode)) (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode)) binary_tree.array_representation.treemath.LeafNodeIndex (binary_tree.array_representation.diff.raw_leaves.closure_1 treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode) (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode))
  (hinv : FreeLoopInv leaf_count iter) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.diff.TreeSyncDiff.free_leaf_index_loop.body leaf_count iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := free_leaf_index_loop_body_ok leaf_count iter hinv
  exact triple_iff_exists_ok.mpr ⟨_, hr, trivial⟩

@[spec] theorem treesync.diff.TreeSyncDiff.free_leaf_index_loop.pf
  (leaf_count : Std.U32)
  (iter : binary_tree.array_representation.sorted_iter.SortedIter (core.iter.adapters.peekable.Peekable (core.iter.adapters.map.Map (alloc.collections.btree.map.Iter binary_tree.array_representation.treemath.LeafNodeIndex treesync.treesync_node.TreeSyncLeafNode) (binary_tree.array_representation.diff.raw_leaves.closure treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode)) (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode)) (core.iter.adapters.peekable.Peekable (core.iter.adapters.map.Map (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter treesync.treesync_node.TreeSyncLeafNode)) (binary_tree.array_representation.tree.ABinaryTree.leaves.closure treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode)) (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode)) binary_tree.array_representation.treemath.LeafNodeIndex (binary_tree.array_representation.diff.raw_leaves.closure_1 treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode) (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.treesync_node.TreeSyncLeafNode))
  (hinv : FreeLoopInv leaf_count iter) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.diff.TreeSyncDiff.free_leaf_index_loop leaf_count iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := free_leaf_index_loop_ok _ leaf_count iter rfl hinv
  exact triple_iff_exists_ok.mpr ⟨_, hr, trivial⟩

@[spec] theorem treesync.diff.TreeSyncDiff.free_leaf_index.pf
  (self : treesync.diff.TreeSyncDiff) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.diff.TreeSyncDiff.free_leaf_index self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨si, hsi, hinv⟩ := abDiff_leaves_ok self.diff
  obtain ⟨r, hr⟩ := free_leaf_index_loop_ok _ 0#u32 si rfl hinv
  unfold treesync.diff.TreeSyncDiff.free_leaf_index
  exact triple_iff_exists_ok.mpr ⟨r, by simp only [hsi, bind_ok]; exact hr, trivial⟩

@[spec] theorem treesync.TreeSync.free_leaf_index.pf
  (self : treesync.TreeSync)
  (hwf : TreeSync.WF self) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.TreeSync.free_leaf_index self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.TreeSync.free_leaf_index
  hax_mvcgen

/-! ## `PublicGroup::leftmost_free_index` -/

@[spec] theorem group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1QueuedProposalOptionLeafNodeIndex.call_mut.pf
  {T1 : Type _}
  (coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst : core.iter.traits.iterator.Iterator T1 group.mls_group.proposal_store.QueuedProposal)
  (c : group.public_group.PublicGroup.leftmost_free_index.closure T1)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1QueuedProposalOptionLeafNodeIndex.call_mut coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1QueuedProposalOptionLeafNodeIndex.call_mut
  hax_mvcgen

/-- The closure of `leftmost_free_index` returns, with its (unit) state unchanged. -/
theorem leftmost_closure_total {T1 : Type _}
    (inst : core.iter.traits.iterator.Iterator T1 group.mls_group.proposal_store.QueuedProposal)
    (qp : group.mls_group.proposal_store.QueuedProposal) :
    ∃ y, (group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1QueuedProposalOptionLeafNodeIndex inst).call_mut () qp = ok (y, ()) := by
  obtain ⟨p, r, snd, t⟩ := qp
  cases p <;> (try cases snd) <;>
    exact ⟨_, by simp [group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1QueuedProposalOptionLeafNodeIndex, group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1QueuedProposalOptionLeafNodeIndex.call_mut,
      group.mls_group.proposal_store.QueuedProposal.impl.proposal,
      group.mls_group.proposal_store.QueuedProposal.impl.sender] <;> rfl⟩

@[spec] theorem group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared1QueuedProposalOptionLeafNodeIndex.call_once.pf
  {T1 : Type _}
  (coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst : core.iter.traits.iterator.Iterator T1 group.mls_group.proposal_store.QueuedProposal)
  (c : group.public_group.PublicGroup.leftmost_free_index.closure T1)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared1QueuedProposalOptionLeafNodeIndex.call_once coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared1QueuedProposalOptionLeafNodeIndex.call_once
  hax_mvcgen

@[spec] theorem group.public_group.PublicGroup.leftmost_free_index.closure_1.Insts.CoreOpsFunctionFnOnceTupleLibraryError.call_once.pf
  {T1 : Type _}
  (coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst : core.iter.traits.iterator.Iterator T1 group.mls_group.proposal_store.QueuedProposal)
  (c : group.public_group.PublicGroup.leftmost_free_index.closure_1 T1)
  (_arg1 : Unit) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.PublicGroup.leftmost_free_index.closure_1.Insts.CoreOpsFunctionFnOnceTupleLibraryError.call_once coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst c _arg1
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.PublicGroup.leftmost_free_index.closure_1.Insts.CoreOpsFunctionFnOnceTupleLibraryError.call_once
  hax_mvcgen

/-- `leftmost_free_index` with a finite iterator of queued proposals (`hq`) on a well-formed group.
`hq` holds for the only caller below `validate_commit` (`validate_*` pass `proposal_queue.queued_proposals()`, a
`Vec` iterator: finite). -/
@[spec] theorem group.public_group.PublicGroup.leftmost_free_index.pf
  {T1 : Type _}
  (coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst : core.iter.traits.iterator.Iterator T1 group.mls_group.proposal_store.QueuedProposal)
  (self : group.public_group.PublicGroup)
  (queued_proposals : T1)
  (hwf : PublicGroup.WF self)
  (hq : ∃ l, Yields coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst queued_proposals l) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.PublicGroup.leftmost_free_index coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst self queued_proposals
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨l, hl⟩ := hq
  obtain ⟨fr, hfr, -⟩ := triple_iff_exists_ok.mp (treesync.TreeSync.free_leaf_index.pf self.treesync hwf)
  have htot : TotalOn (group.public_group.PublicGroup.leftmost_free_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1QueuedProposalOptionLeafNodeIndex coreitertraitsiteratorIteratorT1SharedAQueuedProposalInst) () l :=
    fun x _ => leftmost_closure_total _ x
  obtain ⟨l', -, hy⟩ := yields_filterMap_total _ _ () l queued_proposals hl htot
  have hyc := yields_chain _ (core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator _) _ [fr]
    (once_yields fr) l' _ hy
  have hmin := iterator_min_default_yields _ binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCmpOrd
    (fun a b => ordOfNat a.val b.val) LeafNodeIndex_cmp_eq _ _ hyc
  have hne : minByL (fun a b => ordOfNat a.val b.val) (l' ++ [fr]) ≠ none := by
    cases l' <;> simp [minByL]
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
  unfold group.public_group.PublicGroup.leftmost_free_index
  simp only [group.public_group.PublicGroup.impl.treesync, hfr, bind_ok, core.iter.traits.iterator.Iterator.filter_map,
    iterator_filter_map_default_eq, core.iter.sources.once.once]
  rw [iterator_chain_default_eq _ _ _ _ _ rfl]
  simp only [bind_ok]
  rw [hmin, hm]
  exact triple_iff_exists_ok.mpr ⟨core.result.Result.Ok m, by simp [core.option.Option.ok_or_else], trivial⟩

end openmls
