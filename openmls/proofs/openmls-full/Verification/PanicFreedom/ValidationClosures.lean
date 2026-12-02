/- panic freedom of the closures of `group/public_group/validation.rs` and
`staged_commit.rs` (`validate_*`), their `Keeps` lemmas (they return and keep their state), and the
tactics `d_keeps`, `d_fin`, `d_y`, `d_iter`, `d_vc` that discharge the side goals of `hax_mvcgen`. -/
import OpenmlsFull.Verification.PanicFreedom.ValidationBase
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
@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0LeafNodeShared1SignaturePublicKey.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.closure)
  (tupled_args : treesync.node.leaf_node.LeafNode) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0LeafNodeShared1SignaturePublicKey.call_once c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0LeafNodeShared1SignaturePublicKey.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_9.closure.Insts.CoreOpsFunctionFnOnceTupleShared0UpdatePathVecU8.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_9.closure)
  (tupled_args : treesync.treekem.UpdatePath) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_9.closure.Insts.CoreOpsFunctionFnOnceTupleShared0UpdatePathVecU8.call_once c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_9.closure.Insts.CoreOpsFunctionFnOnceTupleShared0UpdatePathVecU8.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_external_commit.closure)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalBool.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_external_commit.closure)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalBool.call_once c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalBool.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1)
  (tupled_args : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionExtensionType.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1)
  (e : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionExtensionType.call_once c e
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionExtensionType.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2)
  (tupled_args : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnOnceTupleExtensionTypeBool.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2)
  (et : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnOnceTupleExtensionTypeBool.call_once c et
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnOnceTupleExtensionTypeBool.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure)
  (tupled_args : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionBool.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure)
  (e : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionBool.call_once c e
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionBool.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalLeafNodeIndex.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure)
  (tupled_args : group.mls_group.proposal_store.QueuedRemoveProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalLeafNodeIndex.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalLeafNodeIndex.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnOnceTupleQueuedRemoveProposalLeafNodeIndex.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure)
  (qrp : group.mls_group.proposal_store.QueuedRemoveProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnOnceTupleQueuedRemoveProposalLeafNodeIndex.call_once c qrp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnOnceTupleQueuedRemoveProposalLeafNodeIndex.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionLeafNodeIndex.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionLeafNodeIndex.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionLeafNodeIndex.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionLeafNodeIndex.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionLeafNodeIndex.call_once c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalOptionLeafNodeIndex.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10)
  (tupled_args : group.mls_group.proposal_store.QueuedAddProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnOnceTupleQueuedAddProposalVecU8.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10)
  (qap : group.mls_group.proposal_store.QueuedAddProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnOnceTupleQueuedAddProposalVecU8.call_once c qap
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnOnceTupleQueuedAddProposalVecU8.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0SignaturePublicKeyOptionLeafNodeIndex.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_2)
  (tupled_args : ciphersuite.signature.SignaturePublicKey) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0SignaturePublicKeyOptionLeafNodeIndex.call_once c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0SignaturePublicKeyOptionLeafNodeIndex.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3)
  (tupled_args : group.mls_group.proposal_store.QueuedAddProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnOnceTupleQueuedAddProposalVecU8.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3)
  (qap : group.mls_group.proposal_store.QueuedAddProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnOnceTupleQueuedAddProposalVecU8.call_once c qap
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnOnceTupleQueuedAddProposalVecU8.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared0SignaturePublicKeyVecU8.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_4)
  (tupled_args : ciphersuite.signature.SignaturePublicKey) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared0SignaturePublicKeyVecU8.call_once c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared0SignaturePublicKeyVecU8.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared0CommitOptionShared1UpdatePath.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_5)
  (tupled_args : messages.Commit) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared0CommitOptionShared1UpdatePath.call_once c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared0CommitOptionShared1UpdatePath.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnMutTupleShared0UpdatePathNodeVecU8.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6)
  (tupled_args : treesync.treekem.UpdatePathNode) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnMutTupleShared0UpdatePathNodeVecU8.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnMutTupleShared0UpdatePathNodeVecU8.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared0UpdatePathNodeVecU8.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6)
  (upn : treesync.treekem.UpdatePathNode) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared0UpdatePathNodeVecU8.call_once c upn
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared0UpdatePathNodeVecU8.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7)
  (tupled_args : group.mls_group.proposal_store.QueuedAddProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnOnceTupleQueuedAddProposalVecU8.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7)
  (qap : group.mls_group.proposal_store.QueuedAddProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnOnceTupleQueuedAddProposalVecU8.call_once c qap
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnOnceTupleQueuedAddProposalVecU8.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalVecU8.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8)
  (tupled_args : group.mls_group.proposal_store.QueuedUpdateProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalVecU8.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalVecU8.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnOnceTupleQueuedUpdateProposalVecU8.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8)
  (qup : group.mls_group.proposal_store.QueuedUpdateProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnOnceTupleQueuedUpdateProposalVecU8.call_once c qup
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnOnceTupleQueuedUpdateProposalVecU8.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure)
  (tupled_args : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0LeafNodeBool.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure)
  (p : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0LeafNodeBool.call_once c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0LeafNodeBool.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1)
  (tupled_args : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0LeafNodeBool.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1)
  (p : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0LeafNodeBool.call_once c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairLeafNodeIndexShared0LeafNodeBool.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalOptionShared1SignaturePublicKey.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure)
  (tupled_args : group.mls_group.proposal_store.QueuedRemoveProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalOptionShared1SignaturePublicKey.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalOptionShared1SignaturePublicKey.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnOnceTupleQueuedRemoveProposalOptionShared1SignaturePublicKey.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure)
  (qrp : group.mls_group.proposal_store.QueuedRemoveProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnOnceTupleQueuedRemoveProposalOptionShared1SignaturePublicKey.call_once c qrp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnOnceTupleQueuedRemoveProposalOptionShared1SignaturePublicKey.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairLeafNodeIndexShared0LeafNodeBool.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1)
  (tupled_args : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairLeafNodeIndexShared0LeafNodeBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairLeafNodeIndexShared0LeafNodeBool.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3PairLeafNodeIndexShared0LeafNodeBool.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1)
  (p : (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode)) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3PairLeafNodeIndexShared0LeafNodeBool.call_once c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3PairLeafNodeIndexShared0LeafNodeBool.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnMutPairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2)
  (tupled_args : ((std.collections.hash.set.HashSet messages.proposals.ProposalType std.hash.random.RandomState alloc.alloc.Global) × (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode))) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnMutPairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnMutPairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnOncePairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2)
  (p : ((std.collections.hash.set.HashSet messages.proposals.ProposalType std.hash.random.RandomState alloc.alloc.Global) × (binary_tree.array_representation.treemath.LeafNodeIndex × treesync.node.leaf_node.LeafNode))) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnOncePairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal.call_once c p
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnOncePairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalBool.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalBool.call_once c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalBool.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_remove_proposals.closure)
  (tupled_args : group.mls_group.proposal_store.QueuedUpdateProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_remove_proposals.closure)
  (qup : group.mls_group.proposal_store.QueuedUpdateProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError.call_once c qup
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.call_mut.pf
  (c : group.public_group.validation.PublicGroup.validate_update_proposals.closure)
  (tupled_args : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.call_mut
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionBool.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_update_proposals.closure)
  (e : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionBool.call_once c e
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionBool.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

@[spec] theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_9.Insts.CoreOpsFunctionFnOnceTupleShared0CommitOptionVecU8.call_once.pf
  (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_9)
  (tupled_args : messages.Commit) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_9.Insts.CoreOpsFunctionFnOnceTupleShared0CommitOptionVecU8.call_once c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_9.Insts.CoreOpsFunctionFnOnceTupleShared0CommitOptionVecU8.call_once
  d_unfold_cmp
  hax_mvcgen
  all_goals (try d_res); all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.keeps (c : group.public_group.validation.PublicGroup.validate_external_commit.closure) : Keeps group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool
    unfold group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.keeps (c : group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1) : Keeps group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType
    unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.keeps (c : group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2) : Keeps group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool
    unfold group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.keeps (c : group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure) : Keeps group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool
    unfold group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalLeafNodeIndex.keeps (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure) : Keeps group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalLeafNodeIndex c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalLeafNodeIndex
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalLeafNodeIndex.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionLeafNodeIndex.keeps (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1) : Keeps group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionLeafNodeIndex c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionLeafNodeIndex
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionLeafNodeIndex.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.keeps (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10) : Keeps group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8 c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.keeps (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3) : Keeps group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8 c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnMutTupleShared0UpdatePathNodeVecU8.keeps (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6) : Keeps group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnMutTupleShared0UpdatePathNodeVecU8 c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnMutTupleShared0UpdatePathNodeVecU8
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnMutTupleShared0UpdatePathNodeVecU8.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.keeps (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7) : Keeps group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8 c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalVecU8.keeps (c : group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8) : Keeps group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalVecU8 c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalVecU8
    unfold group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalVecU8.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.keeps (c : group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure) : Keeps group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool
    unfold group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.keeps (c : group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1) : Keeps group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool
    unfold group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalOptionShared1SignaturePublicKey.keeps (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure) : Keeps group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalOptionShared1SignaturePublicKey c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalOptionShared1SignaturePublicKey
    unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalOptionShared1SignaturePublicKey.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairLeafNodeIndexShared0LeafNodeBool.keeps (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1) : Keeps group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairLeafNodeIndexShared0LeafNodeBool c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairLeafNodeIndexShared0LeafNodeBool
    unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairLeafNodeIndexShared0LeafNodeBool.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnMutPairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal.keeps (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2) : Keeps group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnMutPairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnMutPairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal
    unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnMutPairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.keeps (c : group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3) : Keeps group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool
    unfold group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError.keeps (c : group.public_group.validation.PublicGroup.validate_remove_proposals.closure) : Keeps group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError
    unfold group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError.call_mut
    hax_mvcgen
    all_goals d_total

theorem group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.keeps (c : group.public_group.validation.PublicGroup.validate_update_proposals.closure) : Keeps group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool
    unfold group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.call_mut
    hax_mvcgen
    all_goals d_total

/-- `Keeps` of the validation closures. -/
macro "d_keeps" : tactic => `(tactic| first
  | exact group.public_group.validation.PublicGroup.validate_external_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.keeps _
  | exact group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.keeps _
  | exact group.public_group.validation.PublicGroup.validate_group_context_extensions_proposal.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.keeps _
  | exact group.public_group.validation.PublicGroup.validate_key_package_for_add_with_lifetime_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.keeps _
  | exact group.public_group.validation.PublicGroup.validate_key_uniqueness.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalLeafNodeIndex.keeps _
  | exact group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalOptionLeafNodeIndex.keeps _
  | exact group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_10.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.keeps _
  | exact group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_3.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.keeps _
  | exact group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_6.Insts.CoreOpsFunctionFnMutTupleShared0UpdatePathNodeVecU8.keeps _
  | exact group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_7.Insts.CoreOpsFunctionFnMutTupleQueuedAddProposalVecU8.keeps _
  | exact group.public_group.validation.PublicGroup.validate_key_uniqueness.closure_8.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalVecU8.keeps _
  | exact group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.keeps _
  | exact group.public_group.validation.PublicGroup.validate_leaf_node_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTuplePairLeafNodeIndexShared0LeafNodeBool.keeps _
  | exact group.public_group.validation.PublicGroup.validate_proposal_type_support.closure.Insts.CoreOpsFunctionFnMutTupleQueuedRemoveProposalOptionShared1SignaturePublicKey.keeps _
  | exact group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairLeafNodeIndexShared0LeafNodeBool.keeps _
  | exact group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_2.Insts.CoreOpsFunctionFnMutPairHashSetProposalTypeRandomStateGlobalPairLeafNodeIndexShared0LeafNodeHashSetProposalTypeRandomStateGlobal.keeps _
  | exact group.public_group.validation.PublicGroup.validate_proposal_type_support.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.keeps _
  | exact group.public_group.validation.PublicGroup.validate_remove_proposals.closure.Insts.CoreOpsFunctionFnMutTupleQueuedUpdateProposalResultLeafNodeIndexProposalValidationError.keeps _
  | exact group.public_group.validation.PublicGroup.validate_update_proposals.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionBool.keeps _)

/-- Finiteness of an adapter chain (depth ≤ 3) over a slice iterator or a finite iterator in context. -/
macro "d_fin0" : tactic => `(tactic| first
  | assumption
  | apply fin_slice_iter
  | apply fin_queued | apply fin_add | apply fin_remove | apply fin_update | apply fin_psk
  | apply fin_filtered
  | (refine fin_enumerate0 _ ?_; assumption))
macro "d_fin1" : tactic => `(tactic| first
  | d_fin0
  | (refine fin_map _ ?_ ?_ <;> first | d_fin0 | d_keeps)
  | (refine fin_filter _ ?_ ?_ <;> first | d_fin0 | d_keeps)
  | (refine fin_filterMap _ ?_ ?_ <;> first | d_fin0 | d_keeps))
macro "d_fin2" : tactic => `(tactic| first
  | d_fin1
  | (refine fin_map _ ?_ ?_ <;> first | d_fin1 | d_keeps)
  | (refine fin_filter _ ?_ ?_ <;> first | d_fin1 | d_keeps)
  | (refine fin_filterMap _ ?_ ?_ <;> first | d_fin1 | d_keeps))
macro "d_fin" : tactic => `(tactic| (show IterFin _ _; first
  | d_fin2
  | (subst_vars; d_fin2)))

/-- `IterY` of an adapter chain (depth ≤ 2). -/
macro "d_y0" : tactic => `(tactic| first
  | assumption
  | (apply IterFin.toY; d_fin)
  | apply y_option_into_iter
  | apply y_vec_into_iter)
macro "d_y1" : tactic => `(tactic| first
  | d_y0
  | (refine y_map _ ?_ ?_ <;> first | d_y0 | d_keeps)
  | (refine y_filterMap _ ?_ ?_ <;> first | d_y0 | d_keeps))
macro "d_y2" : tactic => `(tactic| first
  | d_y1
  | (refine y_map _ ?_ ?_ <;> first | d_y1 | d_keeps)
  | (refine y_filterMap _ ?_ ?_ <;> first | d_y1 | d_keeps))
macro "d_y" : tactic => `(tactic| (show IterY _ _; first
  | d_y2
  | (subst_vars; d_y2)))

/-- An iterator consumer's precondition: a finite iterator (hypothesis, or a slice iterator) and a
validation closure that keeps its state. -/
macro "d_iter" : tactic => `(tactic| first
  | (refine pre_of_fin_keeps ?_ ?_ <;> first | d_fin | d_keeps)
  | d_y
  | (intro b; d_y)
  | exact ⟨_, rfl⟩
  | d_keeps
  | (apply_assumption <;> assumption)
  | d_fin
)

/-- The side goals left by `hax_mvcgen` in the validation proofs. -/
macro "d_vc" : tactic => `(tactic| (repeat' (first
  | assumption
  | (subst_vars; exact PublicGroup.WF.treesync (by assumption))
  | apply And.intro
  | d_iter | d_res | d_total_atom)))

end openmls
