/- panic freedom of `group/mls_group/proposal_store.rs` (ProposalQueue, HashMap model, `from_committed_proposals` and its two loops). -/
import OpenmlsFull.Verification.PanicFreedom.ProposalsProposals
import OpenmlsFull.Verification.PanicFreedom.ProposalsHashRef
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.deprecated.syntax false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace openmls

theorem HashReference.eqTotal : EqTotal ciphersuite.hash_ref.HashReference.Insts.CoreCmpEq := by
  intro a b
  have h := ciphersuite.hash_ref.HashReference.Insts.CoreCmpPartialEqHashReference.eq.pf a b
  obtain ⟨r, hr, -⟩ := Aeneas.Std.triple_iff_exists_ok.1 h
  exact ⟨r, hr⟩

theorem PreSharedKeyId.eqTotal : EqTotal schedule.psk.PreSharedKeyId.Insts.CoreCmpEq := by
  intro a b
  have h := schedule.psk.PreSharedKeyId.Insts.CoreCmpPartialEqPreSharedKeyId.eq.pf a b
  obtain ⟨r, hr, -⟩ := Aeneas.Std.triple_iff_exists_ok.1 h
  exact ⟨r, hr⟩

/-- Discharge the instance-totality side conditions of the collection specs. -/
macro "pf_coll" : tactic => `(tactic| all_goals (try (first
  | exact HashReference.eqTotal
  | exact PreSharedKeyId.eqTotal
  | exact blanket_borrow_total _
  | exact ⟨blanket_borrow_total _, HashReference.eqTotal⟩
  | exact ⟨blanket_borrow_total _, PreSharedKeyId.eqTotal⟩)))

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.get.pf
  (self : group.mls_group.proposal_store.ProposalQueue)
  (proposal_reference : ciphersuite.hash_ref.HashReference) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.get self proposal_reference
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.get
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal.call_mut.pf
  (c : group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1)
  (tupled_args : ciphersuite.hash_ref.HashReference) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal.call_mut
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0HashReferenceOptionShared1QueuedProposal.call_once.pf
  (c : group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1)
  (hr : ciphersuite.hash_ref.HashReference) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0HashReferenceOptionShared1QueuedProposal.call_once c hr
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0HashReferenceOptionShared1QueuedProposal.call_once
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0HashReferenceBool.call_mut.pf
  (c : group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure)
  (tupled_args : ciphersuite.hash_ref.HashReference) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0HashReferenceBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0HashReferenceBool.call_mut
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0HashReferenceBool.call_once.pf
  (c : group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure)
  (hr : ciphersuite.hash_ref.HashReference) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0HashReferenceBool.call_once c hr
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.filtered_by_type.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0HashReferenceBool.call_once
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.filtered_by_type.pf
  (self : group.mls_group.proposal_store.ProposalQueue)
  (proposal_type : messages.proposals.ProposalType) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.filtered_by_type self proposal_type
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.filtered_by_type
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal.call_mut.pf
  (c : group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure)
  (tupled_args : ciphersuite.hash_ref.HashReference) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal.call_mut
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashReferenceOptionShared1QueuedProposal.call_once.pf
  (c : group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure)
  (hr : ciphersuite.hash_ref.HashReference) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashReferenceOptionShared1QueuedProposal.call_once c hr
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashReferenceOptionShared1QueuedProposal.call_once
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.impl.queued_proposals.pf
  (self : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.impl.queued_proposals self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.impl.queued_proposals
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.QueuedProposal.impl.proposal_reference.pf
  (self : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.QueuedProposal.impl.proposal_reference self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.QueuedProposal.impl.proposal_reference
  pf_q
  pf_coll

/-- `ProposalQueue::add` pushes at most one reference. -/
@[spec] theorem group.mls_group.proposal_store.ProposalQueue.add.spec_len
  (self : group.mls_group.proposal_store.ProposalQueue)
  (queued_proposal : group.mls_group.proposal_store.QueuedProposal)
  (hlen : self.proposal_references.val.length < Usize.max) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.add self queued_proposal
  ⦃ ⇓ r => ⌜ r.proposal_references.val.length ≤ self.proposal_references.val.length + 1 ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.add
  pf_q
  pf_coll
  all_goals simp_all

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.add.pf
  (self : group.mls_group.proposal_store.ProposalQueue)
  (queued_proposal : group.mls_group.proposal_store.QueuedProposal)
  (hlen : self.proposal_references.val.length < Usize.max) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.add self queued_proposal
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr, -⟩ := Aeneas.Std.triple_iff_exists_ok.1
    (group.mls_group.proposal_store.ProposalQueue.add.spec_len self queued_proposal hlen)
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, trivial⟩


@[spec] theorem group.mls_group.proposal_store.ProposalQueue.Insts.CoreDefaultDefault.default.spec_empty :
  ⦃ ⌜ True ⌝ ⦄ group.mls_group.proposal_store.ProposalQueue.Insts.CoreDefaultDefault.default
  ⦃ ⇓ r => ⌜ r.proposal_references.val.length = 0 ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.Insts.CoreDefaultDefault.default
  hax_mvcgen
  all_goals (try simp_all)

theorem group.mls_group.proposal_store.ProposalQueue.Insts.CoreDefaultDefault.default.pf :
  ⦃ ⌜ True ⌝ ⦄ group.mls_group.proposal_store.ProposalQueue.Insts.CoreDefaultDefault.default ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr, -⟩ := Aeneas.Std.triple_iff_exists_ok.1 group.mls_group.proposal_store.ProposalQueue.Insts.CoreDefaultDefault.default.spec_empty
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, trivial⟩


@[spec] theorem group.mls_group.proposal_store.QueuedProposal.Insts.CoreCloneClone.clone.pf
  (self : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.QueuedProposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.QueuedProposal.Insts.CoreCloneClone.clone
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalStore.proposals.pf
  (self : group.mls_group.proposal_store.ProposalStore) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalStore.proposals self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalStore.proposals
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedPskProposal.call_mut.pf
  (c : group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedPskProposal.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedPskProposal.call_mut
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedPskProposal.call_once.pf
  (c : group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedPskProposal.call_once c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.psk_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedPskProposal.call_once
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.psk_proposals.pf
  (self : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.psk_proposals self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.psk_proposals
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedUpdateProposal.call_mut.pf
  (c : group.mls_group.proposal_store.ProposalQueue.update_proposals.closure)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedUpdateProposal.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedUpdateProposal.call_mut
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedUpdateProposal.call_once.pf
  (c : group.mls_group.proposal_store.ProposalQueue.update_proposals.closure)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedUpdateProposal.call_once c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.update_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedUpdateProposal.call_once
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.update_proposals.pf
  (self : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.update_proposals self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.update_proposals
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedRemoveProposal.call_mut.pf
  (c : group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedRemoveProposal.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedRemoveProposal.call_mut
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedRemoveProposal.call_once.pf
  (c : group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedRemoveProposal.call_once c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.remove_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedRemoveProposal.call_once
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.remove_proposals.pf
  (self : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.remove_proposals self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.remove_proposals
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedAddProposal.call_mut.pf
  (c : group.mls_group.proposal_store.ProposalQueue.add_proposals.closure)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedAddProposal.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionQueuedAddProposal.call_mut
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedAddProposal.call_once.pf
  (c : group.mls_group.proposal_store.ProposalQueue.add_proposals.closure)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedAddProposal.call_once c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.add_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionQueuedAddProposal.call_once
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.add_proposals.pf
  (self : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.add_proposals self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.add_proposals
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionShared1ReInitProposal.call_mut.pf
  (c : group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionShared1ReInitProposal.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionShared1ReInitProposal.call_mut
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionShared1ReInitProposal.call_once.pf
  (c : group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionShared1ReInitProposal.call_once c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionShared1ReInitProposal.call_once
  pf_q
  pf_coll

theorem ProposalQueue.queued_proposals_eq (self : group.mls_group.proposal_store.ProposalQueue) :
    ∃ it, group.mls_group.proposal_store.ProposalQueue.impl.queued_proposals self = ok ⟨it, self⟩ ∧
      Yields (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
        ciphersuite.hash_ref.HashReference) it self.proposal_references.val := by
  obtain ⟨it, h, hy⟩ := yields_slice_iter self.proposal_references.val
    (self.proposal_references : Slice _) rfl
  refine ⟨it, ?_, hy⟩
  unfold group.mls_group.proposal_store.ProposalQueue.impl.queued_proposals
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_ok, h, iterator_filter_map_default_eq]

theorem ProposalQueue.queued_proposals.closure_total (self : group.mls_group.proposal_store.ProposalQueue) (l : List ciphersuite.hash_ref.HashReference) :
    TotalOn group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal
      self l := by
  intro x _
  obtain ⟨o, ho, -⟩ := Aeneas.Std.triple_iff_exists_ok.1 (group.mls_group.proposal_store.ProposalQueue.get.pf self x)
  exact ⟨o, by simp [group.mls_group.proposal_store.ProposalQueue.queued_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0HashReferenceOptionShared1QueuedProposal.call_mut, ho]⟩

theorem ProposalQueue.reinit_closure_total (l : List group.mls_group.proposal_store.QueuedProposal) :
    TotalOn group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionShared1ReInitProposal
      () l := by
  intro x _
  show ∃ y, group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionShared1ReInitProposal.call_mut () x = ok (y, ())
  unfold group.mls_group.proposal_store.ProposalQueue.reinit_proposal.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionShared1ReInitProposal.call_mut
  simp only [group.mls_group.proposal_store.QueuedProposal.impl.proposal, bind_ok]
  cases x.proposal <;> simp [alloc.Box.Insts.CoreConvertAsRef.as_ref]

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.reinit_proposal.pf
  (self : group.mls_group.proposal_store.ProposalQueue) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.reinit_proposal self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨it, hfm, hy⟩ := ProposalQueue.queued_proposals_eq self
  obtain ⟨l', -, hy'⟩ := yields_filterMap_total _ _ self _ it hy
    (ProposalQueue.queued_proposals.closure_total self _)
  obtain ⟨r, it', hr⟩ := iterator_find_map_default_total _ _ l' _ () hy'
    (ProposalQueue.reinit_closure_total l')
  unfold group.mls_group.proposal_store.ProposalQueue.reinit_proposal
  rw [hfm]
  simp only [bind_ok]
  rw [hr]
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨r, by simp, trivial⟩


@[spec] theorem group.mls_group.proposal_store.QueuedProposal.from_proposal_and_sender.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (ciphersuite1 : openmls_traits.types.Ciphersuite)
  (crypto : T0)
  (proposal : messages.proposals.Proposal)
  (sender : framing.sender.Sender)
  (hhash : CryptoHashTotal openmls_traitscryptoOpenMlsCryptoInst crypto)
  (hp : ProposalSerBounded proposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.QueuedProposal.from_proposal_and_sender openmls_traitscryptoOpenMlsCryptoInst ciphersuite1 crypto proposal sender
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.QueuedProposal.from_proposal_and_sender
  pf_q
  pf_coll


@[spec] theorem group.mls_group.proposal_store.ProposalQueue.from_committed_proposals.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared1LeafNodeIndexBool.call_once.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.mls_group.proposal_store.ProposalQueue.from_committed_proposals.closure.closure T0)
  (tupled_args : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.from_committed_proposals.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared1LeafNodeIndexBool.call_once openmls_traitscryptoOpenMlsCryptoInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.from_committed_proposals.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared1LeafNodeIndexBool.call_once
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.ProposalQueue.from_committed_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RemoveProposalOptionLeafNodeIndex.call_once.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.mls_group.proposal_store.ProposalQueue.from_committed_proposals.closure T0)
  (tupled_args : messages.proposals.RemoveProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.from_committed_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RemoveProposalOptionLeafNodeIndex.call_once openmls_traitscryptoOpenMlsCryptoInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.from_committed_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RemoveProposalOptionLeafNodeIndex.call_once
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.PskProposalDuplicateChecker.check.pf
  (self : group.mls_group.proposal_store.PskProposalDuplicateChecker)
  (proposal : messages.proposals.Proposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.PskProposalDuplicateChecker.check self proposal
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.PskProposalDuplicateChecker.check
  pf_q
  pf_coll

@[spec] theorem group.mls_group.proposal_store.PskProposalDuplicateChecker.Insts.CoreDefaultDefault.default.pf :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.PskProposalDuplicateChecker.Insts.CoreDefaultDefault.default
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.PskProposalDuplicateChecker.Insts.CoreDefaultDefault.default
  pf_q
  pf_coll

/-- The body of the first loop makes progress: the iterator strictly shrinks on `cont`. -/
@[spec] theorem group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0.body.spec_dec
  (iter : core.slice.iter.Iter group.mls_group.proposal_store.QueuedProposal)
  (proposals_by_reference_queue : std.collections.hash.map.HashMap
  ciphersuite.hash_ref.HashReference
  group.mls_group.proposal_store.QueuedProposal std.hash.random.RandomState
  alloc.alloc.Global) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0.body iter proposals_by_reference_queue
  ⦃ ⇓ cf => ⌜ match cf with
      | .cont r => (r.1 : Slice group.mls_group.proposal_store.QueuedProposal).val.length <
          (iter : Slice group.mls_group.proposal_store.QueuedProposal).val.length
      | .done _ => True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0.body
  hax_mvcgen
  all_goals (try simp_all)
  pf_coll
  all_goals (try omega)

theorem group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0.body.pf
  (iter : core.slice.iter.Iter group.mls_group.proposal_store.QueuedProposal)
  (proposals_by_reference_queue : std.collections.hash.map.HashMap
  ciphersuite.hash_ref.HashReference
  group.mls_group.proposal_store.QueuedProposal std.hash.random.RandomState
  alloc.alloc.Global) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0.body iter proposals_by_reference_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr, -⟩ := Aeneas.Std.triple_iff_exists_ok.1 (group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0.body.spec_dec iter proposals_by_reference_queue)
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, trivial⟩


@[spec] theorem group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0.pf
  (iter : core.slice.iter.Iter group.mls_group.proposal_store.QueuedProposal)
  (proposals_by_reference_queue : std.collections.hash.map.HashMap
  ciphersuite.hash_ref.HashReference
  group.mls_group.proposal_store.QueuedProposal std.hash.random.RandomState
  alloc.alloc.Global) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0 iter proposals_by_reference_queue
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0
  apply loop_pf_of_dec' _ (fun s => (s.1 : Slice group.mls_group.proposal_store.QueuedProposal).val.length)
  rintro ⟨it, m⟩
  dsimp only
  have h := group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop0.body.spec_dec it m
  convert h using 4
  rename_i cf
  cases cf <;> simp


/-- One iteration of the second loop: returns, consumes one proposal on `cont`, and keeps
`#queue + #remaining ≤ usize::MAX` (so that `ProposalQueue::add` never overflows). -/
@[spec] theorem group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1.body.spec_dec
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (lf : log.LevelFilter)
  (ciphersuite1 : openmls_traits.types.Ciphersuite)
  (crypto : T0)
  (proposals_by_reference_queue : std.collections.hash.map.HashMap ciphersuite.hash_ref.HashReference group.mls_group.proposal_store.QueuedProposal std.hash.random.RandomState alloc.alloc.Global)
  (iter : alloc.vec.into_iter.IntoIter messages.proposals.ProposalOrRef)
  (sender : framing.sender.Sender)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue)
  (psk_proposal_duplicate_checker : group.mls_group.proposal_store.PskProposalDuplicateChecker)
  (hhash : CryptoHashTotal openmls_traitscryptoOpenMlsCryptoInst crypto)
  (hps : ProposalSerOn (iter : Slice messages.proposals.ProposalOrRef).val)
  (hq : proposal_queue.proposal_references.val.length +
    (iter : Slice messages.proposals.ProposalOrRef).val.length ≤ Usize.max) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1.body openmls_traitscryptoOpenMlsCryptoInst lf ciphersuite1 crypto proposals_by_reference_queue iter sender proposal_queue psk_proposal_duplicate_checker
  ⦃ ⇓ cf => ⌜ match cf with
      | .cont r => (r.1 : Slice messages.proposals.ProposalOrRef).val.length <
            (iter : Slice messages.proposals.ProposalOrRef).val.length ∧
          (r.2.2.1.proposal_references.val.length + (r.1 : Slice messages.proposals.ProposalOrRef).val.length ≤ Usize.max ∧
            ProposalSerOn (r.1 : Slice messages.proposals.ProposalOrRef).val)
      | .done _ => True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1.body
  hax_mvcgen
  try_vcs [errors.FromCommittedProposalsError.Insts.CoreConvertFromLibraryError.from]
  pf_coll
  all_goals (try (exact ProposalSerOn.bounded hps (by simp_all)))
  all_goals (try simp_all [log.Level.rank, log.LevelFilter.rank])
  all_goals (try (first
    | exact ⟨by omega, ProposalSerOn.tail hps⟩
    | (refine ⟨by omega, fun p hp => hps p ?_⟩; simp_all)))
  all_goals (try omega)

theorem group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1.body.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (lf : log.LevelFilter)
  (ciphersuite1 : openmls_traits.types.Ciphersuite)
  (crypto : T0)
  (proposals_by_reference_queue : std.collections.hash.map.HashMap ciphersuite.hash_ref.HashReference group.mls_group.proposal_store.QueuedProposal std.hash.random.RandomState alloc.alloc.Global)
  (iter : alloc.vec.into_iter.IntoIter messages.proposals.ProposalOrRef)
  (sender : framing.sender.Sender)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue)
  (psk_proposal_duplicate_checker : group.mls_group.proposal_store.PskProposalDuplicateChecker)
  (hhash : CryptoHashTotal openmls_traitscryptoOpenMlsCryptoInst crypto)
  (hps : ProposalSerOn (iter : Slice messages.proposals.ProposalOrRef).val)
  (hq : proposal_queue.proposal_references.val.length +
    (iter : Slice messages.proposals.ProposalOrRef).val.length ≤ Usize.max) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1.body openmls_traitscryptoOpenMlsCryptoInst lf ciphersuite1 crypto proposals_by_reference_queue iter sender proposal_queue psk_proposal_duplicate_checker
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr, -⟩ := Aeneas.Std.triple_iff_exists_ok.1 (group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1.body.spec_dec openmls_traitscryptoOpenMlsCryptoInst lf ciphersuite1 crypto proposals_by_reference_queue iter sender proposal_queue psk_proposal_duplicate_checker hhash hps hq)
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, trivial⟩


@[spec] theorem group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (lf : log.LevelFilter)
  (iter : alloc.vec.into_iter.IntoIter messages.proposals.ProposalOrRef)
  (ciphersuite1 : openmls_traits.types.Ciphersuite)
  (crypto : T0)
  (sender : framing.sender.Sender)
  (proposals_by_reference_queue : std.collections.hash.map.HashMap ciphersuite.hash_ref.HashReference group.mls_group.proposal_store.QueuedProposal std.hash.random.RandomState alloc.alloc.Global)
  (proposal_queue : group.mls_group.proposal_store.ProposalQueue)
  (psk_proposal_duplicate_checker : group.mls_group.proposal_store.PskProposalDuplicateChecker)
  (hhash : CryptoHashTotal openmls_traitscryptoOpenMlsCryptoInst crypto)
  (hps : ProposalSerOn (iter : Slice messages.proposals.ProposalOrRef).val)
  (hq : proposal_queue.proposal_references.val.length +
    (iter : Slice messages.proposals.ProposalOrRef).val.length ≤ Usize.max) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1 openmls_traitscryptoOpenMlsCryptoInst lf iter ciphersuite1 crypto sender proposals_by_reference_queue proposal_queue psk_proposal_duplicate_checker
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1
  apply loop_pf_of_dec _
    (fun s => (s.1 : Slice messages.proposals.ProposalOrRef).val.length)
    (fun s => s.2.2.1.proposal_references.val.length +
      (s.1 : Slice messages.proposals.ProposalOrRef).val.length ≤ Usize.max ∧
      ProposalSerOn (s.1 : Slice messages.proposals.ProposalOrRef).val) ⟨hq, hps⟩
  rintro ⟨it, s, q, p⟩ hx
  dsimp only at hx ⊢
  have h := group.mls_group.proposal_store.ProposalQueue.from_committed_proposals_loop1.body.spec_dec openmls_traitscryptoOpenMlsCryptoInst lf ciphersuite1 crypto
    proposals_by_reference_queue it s q p hhash hx.2 hx.1
  convert h using 4
  rename_i cf
  cases cf <;> simp


@[spec] theorem group.mls_group.proposal_store.ProposalQueue.from_committed_proposals.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (ciphersuite1 : openmls_traits.types.Ciphersuite)
  (crypto : T0)
  (committed_proposals : alloc.vec.Vec messages.proposals.ProposalOrRef)
  (proposal_store : group.mls_group.proposal_store.ProposalStore)
  (sender : framing.sender.Sender)
  (hhash : CryptoHashTotal openmls_traitscryptoOpenMlsCryptoInst crypto)
  (hps : ProposalSerOn (committed_proposals : Slice messages.proposals.ProposalOrRef).val) :
  ⦃ ⌜ True ⌝ ⦄
  group.mls_group.proposal_store.ProposalQueue.from_committed_proposals openmls_traitscryptoOpenMlsCryptoInst ciphersuite1 crypto committed_proposals proposal_store sender
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.mls_group.proposal_store.ProposalQueue.from_committed_proposals
  hax_mvcgen
  all_goals (try simp_all [log.Level.rank, log.LevelFilter.rank])


end openmls
