/- panic freedom of the set-level checks of `group/public_group/validation.rs`
(`validate_proposal_type_support`, `validate_key_uniqueness` and the `insert_unique_*` helpers). -/
import OpenmlsFull.Verification.PanicFreedom.ValidationProposals
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000
namespace openmls

@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support self proposal_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.insert_unique_signature_keys_loop.body.pf
  {T0 : Type _}
  (coreitertraitsiteratorIteratorT0VecU8Inst : core.iter.traits.iterator.Iterator T0 (alloc.vec.Vec Std.U8))
  (iter : T0)
  (signature_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (hiter : IterY coreitertraitsiteratorIteratorT0VecU8Inst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.insert_unique_signature_keys_loop.body coreitertraitsiteratorIteratorT0VecU8Inst iter signature_key_set
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (hiter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.insert_unique_signature_keys_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.insert_unique_signature_keys_loop.pf
  {T0 : Type _}
  (coreitertraitsiteratorIteratorT0VecU8Inst : core.iter.traits.iterator.Iterator T0 (alloc.vec.Vec Std.U8))
  (iter : T0)
  (signature_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (hiter : IterY coreitertraitsiteratorIteratorT0VecU8Inst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.insert_unique_signature_keys_loop coreitertraitsiteratorIteratorT0VecU8Inst iter signature_key_set
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (hiter).inv
  unfold group.public_group.validation.insert_unique_signature_keys_loop
  refine loop_pf _ (fun n (st : _ × _) => IterInv coreitertraitsiteratorIteratorT0VecU8Inst n st.1) ?_ n _ hn
  rintro n ⟨it, st⟩ ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.insert_unique_signature_keys_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.insert_unique_signature_keys.pf
  {T0 : Type _}
  (coreitertraitsiteratorIteratorT0VecU8Inst : core.iter.traits.iterator.Iterator T0 (alloc.vec.Vec Std.U8))
  (signature_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (signature_keys : T0)
  (hiter : IterY coreitertraitsiteratorIteratorT0VecU8Inst signature_keys) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.insert_unique_signature_keys coreitertraitsiteratorIteratorT0VecU8Inst signature_key_set signature_keys
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.insert_unique_signature_keys
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.insert_unique_encryption_keys_loop.body.pf
  {T0 : Type _}
  (coreitertraitsiteratorIteratorT0VecU8Inst : core.iter.traits.iterator.Iterator T0 (alloc.vec.Vec Std.U8))
  (init_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (iter : T0)
  (encryption_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (hiter : IterY coreitertraitsiteratorIteratorT0VecU8Inst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.insert_unique_encryption_keys_loop.body coreitertraitsiteratorIteratorT0VecU8Inst init_key_set iter encryption_key_set
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (hiter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.insert_unique_encryption_keys_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.insert_unique_encryption_keys_loop.pf
  {T0 : Type _}
  (coreitertraitsiteratorIteratorT0VecU8Inst : core.iter.traits.iterator.Iterator T0 (alloc.vec.Vec Std.U8))
  (iter : T0)
  (init_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (encryption_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (hiter : IterY coreitertraitsiteratorIteratorT0VecU8Inst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.insert_unique_encryption_keys_loop coreitertraitsiteratorIteratorT0VecU8Inst iter init_key_set encryption_key_set
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (hiter).inv
  unfold group.public_group.validation.insert_unique_encryption_keys_loop
  refine loop_pf _ (fun n (st : _ × _) => IterInv coreitertraitsiteratorIteratorT0VecU8Inst n st.1) ?_ n _ hn
  rintro n ⟨it, st⟩ ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.insert_unique_encryption_keys_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.insert_unique_encryption_keys.pf
  {T0 : Type _}
  (coreitertraitsiteratorIteratorT0VecU8Inst : core.iter.traits.iterator.Iterator T0 (alloc.vec.Vec Std.U8))
  (init_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (encryption_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (encryption_keys : T0)
  (hiter : IterY coreitertraitsiteratorIteratorT0VecU8Inst encryption_keys) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.insert_unique_encryption_keys coreitertraitsiteratorIteratorT0VecU8Inst init_key_set encryption_key_set encryption_keys
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.insert_unique_encryption_keys
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.insert_unique_init_keys_loop.body.pf
  {T0 : Type _}
  (coreitertraitsiteratorIteratorT0VecU8Inst : core.iter.traits.iterator.Iterator T0 (alloc.vec.Vec Std.U8))
  (encryption_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (iter : T0)
  (init_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (hiter : IterY coreitertraitsiteratorIteratorT0VecU8Inst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.insert_unique_init_keys_loop.body coreitertraitsiteratorIteratorT0VecU8Inst encryption_key_set iter init_key_set
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (hiter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.insert_unique_init_keys_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.insert_unique_init_keys_loop.pf
  {T0 : Type _}
  (coreitertraitsiteratorIteratorT0VecU8Inst : core.iter.traits.iterator.Iterator T0 (alloc.vec.Vec Std.U8))
  (iter : T0)
  (encryption_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (init_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (hiter : IterY coreitertraitsiteratorIteratorT0VecU8Inst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.insert_unique_init_keys_loop coreitertraitsiteratorIteratorT0VecU8Inst iter encryption_key_set init_key_set
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (hiter).inv
  unfold group.public_group.validation.insert_unique_init_keys_loop
  refine loop_pf _ (fun n (st : _ × _) => IterInv coreitertraitsiteratorIteratorT0VecU8Inst n st.1) ?_ n _ hn
  rintro n ⟨it, st⟩ ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.insert_unique_init_keys_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.insert_unique_init_keys.pf
  {T0 : Type _}
  (coreitertraitsiteratorIteratorT0VecU8Inst : core.iter.traits.iterator.Iterator T0 (alloc.vec.Vec Std.U8))
  (encryption_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (init_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (init_keys : T0)
  (hiter : IterY coreitertraitsiteratorIteratorT0VecU8Inst init_keys) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.insert_unique_init_keys coreitertraitsiteratorIteratorT0VecU8Inst encryption_key_set init_key_set init_keys
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.insert_unique_init_keys
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness_loop.body.pf
  (removed_members : std.collections.hash.set.HashSet binary_tree.array_representation.treemath.LeafNodeIndex std.hash.random.RandomState alloc.alloc.Global)
  (replaced_leaf : core.option.Option binary_tree.array_representation.treemath.LeafNodeIndex)
  (iter : core.iter.adapters.map.Map (core.iter.adapters.filter_map.FilterMap (core.iter.adapters.map.Map (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter treesync.treesync_node.TreeSyncLeafNode)) (binary_tree.array_representation.tree.ABinaryTree.leaves.closure treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode)) treesync.TreeSync.full_leaf_members.closure) treesync.TreeSync.full_leaf_members.closure_1)
  (signature_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (encryption_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (hiter : IterY MembersIterInst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness_loop.body removed_members replaced_leaf iter signature_key_set encryption_key_set
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (hiter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness_loop.pf
  (iter : core.iter.adapters.map.Map (core.iter.adapters.filter_map.FilterMap (core.iter.adapters.map.Map (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter treesync.treesync_node.TreeSyncLeafNode)) (binary_tree.array_representation.tree.ABinaryTree.leaves.closure treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode)) treesync.TreeSync.full_leaf_members.closure) treesync.TreeSync.full_leaf_members.closure_1)
  (signature_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (encryption_key_set : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8) std.hash.random.RandomState alloc.alloc.Global)
  (removed_members : std.collections.hash.set.HashSet binary_tree.array_representation.treemath.LeafNodeIndex std.hash.random.RandomState alloc.alloc.Global)
  (replaced_leaf : core.option.Option binary_tree.array_representation.treemath.LeafNodeIndex)
  (hiter : IterY MembersIterInst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness_loop iter signature_key_set encryption_key_set removed_members replaced_leaf
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (hiter).inv
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness_loop
  refine loop_pf _ (fun n (st : _ × _) => IterInv MembersIterInst n st.1) ?_ n _ hn
  rintro n ⟨it, st⟩ ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue)
  (commit : core.option.Option messages.Commit)
  (sender : framing.sender.Sender)
  (path_leaf_signature_key : core.option.Option ciphersuite.signature.SignaturePublicKey) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness self proposal_queue commit sender path_leaf_signature_key
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

end openmls
