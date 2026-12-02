/- panic freedom of the proposal checks of `group/public_group/validation.rs`
(the `validate_*_proposals` functions, their loops, `validate_capabilities`,
`validate_external_commit`, `check_extension_support`). -/
import OpenmlsFull.Verification.PanicFreedom.ValidationLeaf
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
@[spec] theorem group.public_group.validation.PublicGroup.check_extension_support_loop.body.pf
  (extensions1 : Slice extensions.ExtensionType)
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.map.Map (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter treesync.treesync_node.TreeSyncLeafNode)) (binary_tree.array_representation.tree.ABinaryTree.leaves.closure treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode)) treesync.TreeSync.full_leaves.closure)
  (hiter : IterY FullLeavesIterInst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.check_extension_support_loop.body extensions1 iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (hiter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.check_extension_support_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.check_extension_support_loop.pf
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.map.Map (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter treesync.treesync_node.TreeSyncLeafNode)) (binary_tree.array_representation.tree.ABinaryTree.leaves.closure treesync.treesync_node.TreeSyncLeafNode treesync.treesync_node.TreeSyncParentNode)) treesync.TreeSync.full_leaves.closure)
  (extensions1 : Slice extensions.ExtensionType)
  (hiter : IterY FullLeavesIterInst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.check_extension_support_loop iter extensions1
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (hiter).inv
  unfold group.public_group.validation.PublicGroup.check_extension_support_loop
  refine loop_pf _ (fun n st => IterInv FullLeavesIterInst n st) ?_ n _ hn
  rintro n it ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.check_extension_support_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.PublicGroup.check_extension_support.pf
  (self : group.public_group.PublicGroup)
  (extensions1 : Slice extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.check_extension_support self extensions1
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.check_extension_support
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_add_proposals_loop.body.pf
  (self : group.public_group.PublicGroup)
  (lifetime_policy : group.mls_group.creation.LeafNodeLifetimePolicy)
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.add_proposals.closure) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_add_proposals_loop.body self lifetime_policy iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (fin_add iter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_add_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_add_proposals_loop.pf
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.add_proposals.closure)
  (self : group.public_group.PublicGroup)
  (lifetime_policy : group.mls_group.creation.LeafNodeLifetimePolicy) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_add_proposals_loop iter self lifetime_policy
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (fin_add iter).inv
  unfold group.public_group.validation.PublicGroup.validate_add_proposals_loop
  refine loop_pf _ (fun n st => IterInv AddIterInst n st) ?_ n _ hn
  rintro n it ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_add_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.PublicGroup.validate_add_proposals.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue)
  (lifetime_policy : group.mls_group.creation.LeafNodeLifetimePolicy) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_add_proposals self proposal_queue lifetime_policy
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_add_proposals
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_capabilities_loop.body.pf
  (self : group.public_group.PublicGroup)
  (iter : core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_capabilities_loop.body self iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (fin_queued iter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_capabilities_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_capabilities_loop.pf
  (iter : core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure)
  (self : group.public_group.PublicGroup) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_capabilities_loop iter self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (fin_queued iter).inv
  unfold group.public_group.validation.PublicGroup.validate_capabilities_loop
  refine loop_pf _ (fun n st => IterInv QueuedIterInst n st) ?_ n _ hn
  rintro n it ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_capabilities_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.PublicGroup.validate_capabilities.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_capabilities self proposal_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_capabilities
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_update_proposals_loop.body.pf
  (self : group.public_group.PublicGroup)
  (committer : binary_tree.array_representation.treemath.LeafNodeIndex)
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.update_proposals.closure) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_update_proposals_loop.body self committer iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (fin_update iter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_update_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_update_proposals_loop.pf
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.update_proposals.closure)
  (self : group.public_group.PublicGroup)
  (committer : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_update_proposals_loop iter self committer
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (fin_update iter).inv
  unfold group.public_group.validation.PublicGroup.validate_update_proposals_loop
  refine loop_pf _ (fun n st => IterInv UpdateIterInst n st) ?_ n _ hn
  rintro n it ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_update_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.PublicGroup.validate_update_proposals.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue)
  (committer : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_update_proposals self proposal_queue committer
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_update_proposals
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_remove_proposals_loop.body.pf
  (self : group.public_group.PublicGroup)
  (updates_set : std.collections.hash.set.HashSet binary_tree.array_representation.treemath.LeafNodeIndex std.hash.random.RandomState alloc.alloc.Global)
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure)
  (removes_set : std.collections.hash.set.HashSet binary_tree.array_representation.treemath.LeafNodeIndex std.hash.random.RandomState alloc.alloc.Global)
  (hWF : PublicGroup.WF self) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_remove_proposals_loop.body self updates_set iter removes_set
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (fin_remove iter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_remove_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_remove_proposals_loop.pf
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure)
  (self : group.public_group.PublicGroup)
  (updates_set : std.collections.hash.set.HashSet binary_tree.array_representation.treemath.LeafNodeIndex std.hash.random.RandomState alloc.alloc.Global)
  (removes_set : std.collections.hash.set.HashSet binary_tree.array_representation.treemath.LeafNodeIndex std.hash.random.RandomState alloc.alloc.Global)
  (hWF : PublicGroup.WF self) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_remove_proposals_loop iter self updates_set removes_set
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (fin_remove iter).inv
  unfold group.public_group.validation.PublicGroup.validate_remove_proposals_loop
  refine loop_pf _ (fun n st => IterInv RemoveIterInst n st.1) ?_ n _ hn
  rintro n ⟨it, st⟩ ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_remove_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.PublicGroup.validate_remove_proposals.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue)
  (hWF : PublicGroup.WF self) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_remove_proposals self proposal_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_remove_proposals
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals_loop.body.pf
  (self : group.public_group.PublicGroup)
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure)
  (visited_psk_ids : alloc.collections.btree.set.BTreeSet schedule.psk.PreSharedKeyId alloc.alloc.Global) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals_loop.body self iter visited_psk_ids
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (fin_psk iter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals_loop.pf
  (iter : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure)
  (self : group.public_group.PublicGroup)
  (visited_psk_ids : alloc.collections.btree.set.BTreeSet schedule.psk.PreSharedKeyId alloc.alloc.Global) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals_loop iter self visited_psk_ids
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (fin_psk iter).inv
  unfold group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals_loop
  refine loop_pf _ (fun n st => IterInv PskIterInst n st.1) ?_ n _ hn
  rintro n ⟨it, st⟩ ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals self proposal_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_pre_shared_key_proposals
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_external_commit.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_external_commit self proposal_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_external_commit
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal_loop.body.pf
  (self : group.public_group.PublicGroup)
  (iter : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter.Filter (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure) group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1))
  (hiter : IterY GceIterInst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal_loop.body self iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (hiter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal_loop.pf
  (iter : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.filter_map.FilterMap (core.iter.adapters.filter.Filter (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure) group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1))
  (self : group.public_group.PublicGroup)
  (hiter : IterY GceIterInst iter) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal_loop iter self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (hiter).inv
  unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal_loop
  refine loop_pf _ (fun n st => IterInv GceIterInst n st) ?_ n _ hn
  rintro n it ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal self proposal_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

end openmls
