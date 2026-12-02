/- panic freedom of the closures of `PublicGroup::validate_commit`
(`group/public_group/staged_commit.rs`) and their `Keeps` lemmas. -/
import OpenmlsFull.Verification.PanicFreedom.ValidationKeys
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

/-- `d_unfold_cmp`, plus `Option::filter` (its spec takes a schematic post). -/
macro_rules | `(tactic| d_unfold_cmp) => `(tactic| try simp only [core.cmp.PartialEq.ne.default,
  core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.gt.default,
  core.cmp.PartialOrd.ge.default, core.Shared1A.Insts.CoreCmpPartialEqShared0B.ne,
  core.Shared1A.Insts.CoreCmpPartialEqShared0B.eq, group.GroupId.Insts.CoreCmpPartialEqGroupId,
  core.result.Result.map_err, core.result.Result.map, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
  core.option.Option.map, core.option.Option.and_then, core.option.Option.filter])
@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure T0)
  (tupled_args : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut openmls_traitscryptoOpenMlsCryptoInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalBool.call_once.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure T0)
  (qp : group.mls_group.proposal_store.QueuedProposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalBool.call_once openmls_traitscryptoOpenMlsCryptoInst c qp
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QueuedProposalBool.call_once
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ProposalBool.call_once.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.closure T0)
  (tupled_args : messages.proposals.Proposal) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ProposalBool.call_once openmls_traitscryptoOpenMlsCryptoInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ProposalBool.call_once
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc

theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.keeps {T0 : Type _} (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
    (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure T0) : Keeps (group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool openmls_traitscryptoOpenMlsCryptoInst) c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool
    unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.call_mut
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

macro_rules | `(tactic| d_keeps) => `(tactic| exact group.public_group.staged_commit.PublicGroup.validate_commit.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0QueuedProposalBool.keeps _ _)

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0ProposalOrRefBool.call_mut.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure T0)
  (tupled_args : messages.proposals.ProposalOrRef) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0ProposalOrRefBool.call_mut openmls_traitscryptoOpenMlsCryptoInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0ProposalOrRefBool.call_mut
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool.call_mut.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure_1 T0)
  (tupled_args : messages.proposals.ProposalOrRef) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool.call_mut openmls_traitscryptoOpenMlsCryptoInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool.call_mut
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ProposalOrRefBool.call_once.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure T0)
  (por : messages.proposals.ProposalOrRef) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ProposalOrRefBool.call_once openmls_traitscryptoOpenMlsCryptoInst c por
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ProposalOrRefBool.call_once
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ProposalOrRefBool.call_once.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure_1 T0)
  (por : messages.proposals.ProposalOrRef) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ProposalOrRefBool.call_once openmls_traitscryptoOpenMlsCryptoInst c por
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ProposalOrRefBool.call_once
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure_2.Insts.CoreOpsFunctionFnOnceTupleFromCommittedProposalsErrorStageCommitError.call_once.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure_2 T0)
  (tupled_args : group.errors.FromCommittedProposalsError) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit.closure_2.Insts.CoreOpsFunctionFnOnceTupleFromCommittedProposalsErrorStageCommitError.call_once openmls_traitscryptoOpenMlsCryptoInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure_2.Insts.CoreOpsFunctionFnOnceTupleFromCommittedProposalsErrorStageCommitError.call_once
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc

@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared0UpdatePathShared1SignaturePublicKey.call_once.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure_3 T0)
  (tupled_args : treesync.treekem.UpdatePath) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared0UpdatePathShared1SignaturePublicKey.call_once openmls_traitscryptoOpenMlsCryptoInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared0UpdatePathShared1SignaturePublicKey.call_once
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc

theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0ProposalOrRefBool.keeps {T0 : Type _} (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
    (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure T0) : Keeps (group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0ProposalOrRefBool openmls_traitscryptoOpenMlsCryptoInst) c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0ProposalOrRefBool
    unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0ProposalOrRefBool.call_mut
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

macro_rules | `(tactic| d_keeps) => `(tactic| exact group.public_group.staged_commit.PublicGroup.validate_commit.closure.Insts.CoreOpsFunctionFnMutTupleShared0ProposalOrRefBool.keeps _ _)

theorem group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool.keeps {T0 : Type _} (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
    (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure_1 T0) : Keeps (group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool openmls_traitscryptoOpenMlsCryptoInst) c :=
  Keeps.of_triple fun x => by
    unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool
    unfold group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool.call_mut
    d_unfold_cmp
    hax_mvcgen
    all_goals d_vc

macro_rules | `(tactic| d_keeps) => `(tactic| exact group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool.keeps _ _)

end openmls
