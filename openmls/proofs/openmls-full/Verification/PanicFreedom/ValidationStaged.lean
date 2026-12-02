/- panic freedom of the `validate_*` helpers of `group/public_group/staged_commit.rs`
(`validate_no_external_init_proposals`, `validate_reinit_proposals`). -/
import OpenmlsFull.Verification.PanicFreedom.ValidationClosures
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
@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals_loop.body.pf
  (iter : core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals_loop.body iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, l, hy, -⟩ := (fin_queued iter).inv
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals_loop.pf
  (iter : core.iter.adapters.filter_map.FilterMap (core.slice.iter.Iter ciphersuite.hash_ref.HashReference) group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals_loop iter
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨n, hn⟩ := (fin_queued iter).inv
  unfold group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals_loop
  refine loop_pf _ (fun n st => IterInv QueuedIterInst n st) ?_ n _ hn
  rintro n it ⟨l, hy, rfl⟩
  rcases hy.next_cases with ⟨it', hnext⟩ | ⟨x, it', xs, rfl, hnext, hy'⟩
  all_goals
    try simp only [QueuedIterInst, AddIterInst, RemoveIterInst, UpdateIterInst, PskIterInst, FilteredIterInst, LeavesIterInst, FullLeavesIterInst, MembersIterInst, GceIterInst] at hnext
    unfold group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals_loop.body
    simp only [hnext]
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc
    all_goals exact ⟨_, Nat.lt_succ_self _, _, hy', rfl⟩

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals self proposal_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_no_external_init_proposals
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_reinit_proposals.pf
  (self : group.public_group.PublicGroup)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_reinit_proposals self proposal_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_reinit_proposals
  d_unfold_cmp
  hax_mvcgen
  all_goals d_vc

end openmls
