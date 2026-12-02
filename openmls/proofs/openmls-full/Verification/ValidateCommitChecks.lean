/- Functional correctness of the stateless checks of `PublicGroup::validate_commit`
(`group/public_group/staged_commit.rs`): if it returns `Ok`, the message is for the group's
epoch (valn1201), is a Commit, comes from a member or a new member (external commit), and an
external commit has a path (valn0405) and at most one inline Remove proposal (valn0402).

`CommitChecks` states these checks in Lean; `ValidateCommit.lean` relates it to the Rust spec
functions of the hax contract. The proof reruns the panic-freedom proof script of
`validate_commit.pf` with this postcondition: `hax_mvcgen` keeps the facts of the path that leads
to each `Ok` (the branch conditions and the values of the comparisons), and `close_checks`
reads the checks off them. -/
import OpenmlsFull.Verification.PanicFreedom.Top
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option mvcgen.warning false
set_option maxHeartbeats 4000000
namespace openmls

/-! ## The checks, in Lean -/

/-- `por` is an inline Remove proposal. -/
def isInlineRemove : messages.proposals.ProposalOrRef → Bool
  | .Proposal (.Remove _) => true
  | _ => false

/-- The sender is `NewMemberCommit` (an external commit). -/
def isNMC : framing.sender.Sender → Bool
  | .NewMemberCommit => true
  | _ => false

/-- The stateless checks of `validate_commit`, as they are proved (see `ValidateCommit.lean` for
the correspondence with the Rust contract). -/
def CommitChecks (self : group.public_group.PublicGroup)
    (mc : framing.mls_auth_content.AuthenticatedContent) : Prop :=
  mc.content.epoch = self.group_context.epoch ∧
  ∃ c, mc.content.body = .Commit c ∧
   ((∃ i, mc.content.sender = .Member i) ∨
    (mc.content.sender = .NewMemberCommit ∧ c.path.isSome ∧
       (c.proposals.val.filter isInlineRemove).length ≤ 1))

/-! ## Lemmas about the code of `validate_commit` -/

/-- The closure of `filter(|prop| prop.as_proposal().filter(|p| p.is_remove()).is_some())`. -/
theorem closure_1_pure {T0 : Type _} (inst : openmls_traits.crypto.OpenMlsCrypto T0)
    (c : group.public_group.staged_commit.PublicGroup.validate_commit.closure_1 T0)
    (x : messages.proposals.ProposalOrRef) :
    group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool.call_mut inst c x
      = ok (isInlineRemove x, c) := by
  cases c
  cases x with
  | Reference r =>
    simp [group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool.call_mut,
      messages.proposals.ProposalOrRef.as_proposal, core.option.Option.filter, core.option.Option.is_some, isInlineRemove]
  | Proposal p =>
    cases p <;> simp [group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool.call_mut,
      messages.proposals.ProposalOrRef.as_proposal, core.option.Option.filter, core.option.Option.is_some, isInlineRemove,
      group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ProposalBool.call_once,
      messages.proposals.Proposal.is_remove]

/-- `sender == &Sender::NewMemberCommit` (derived `PartialEq`). -/
theorem sender_eq_nmc (s : framing.sender.Sender) :
    framing.sender.Sender.Insts.CoreCmpPartialEqSender.eq s framing.sender.Sender.NewMemberCommit
      = ok (isNMC s) := by
  cases s <;> rfl

/-- The `count()` of inline Remove proposals is the length of the filtered list. -/
theorem inline_remove_count_le {T0 : Type _} (inst : openmls_traits.crypto.OpenMlsCrypto T0)
    (l : List messages.proposals.ProposalOrRef)
    (it : core.slice.iter.Iter messages.proposals.ProposalOrRef)
    (hit : (it : Slice messages.proposals.ProposalOrRef).val = l) (n : Usize) (hn : ¬ n > 1#usize)
    (h : ∀ l', Yields (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
          (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT messages.proposals.ProposalOrRef)
          (group.public_group.staged_commit.PublicGroup.validate_commit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ProposalOrRefBool
            inst)) { iter := it, predicate := () } l' → n.val = l'.length) :
    (l.filter isInlineRemove).length ≤ 1 := by
  have := h _ (yields_filter _ _ () isInlineRemove l it (yields_iter_of_val l it hit)
    (fun x _ => closure_1_pure inst () x))
  simp only [GT.gt, UScalar.lt_equiv] at hn
  scalar_tac

theorem epoch_of {a b : group.GroupEpoch} (h : ¬decide (decide (a = b) = false) = true) : a = b := by
  by_contra hne
  exact h (by simp [hne])

theorem isSome_of {α : Type _} {o : Option α} {x : α} (h : o = some x) : o.isSome = true := by
  simp [h]

/-- Closes the postcondition at an `Ok` return of `validate_commit`. -/
macro "close_checks" : tactic => `(tactic| (
  subst_vars
  first
  | exact epoch_of (by assumption)
  | (refine ⟨_, (‹framing.mls_content.FramedContentBody.Commit _ = _›).symm, ?_⟩
     rcases hs : (‹framing.mls_auth_content.AuthenticatedContent›).content.sender with i | e | _ | _
     · exact Or.inl ⟨i, hs⟩
     · simp only [hs, isNMC, reduceCtorEq] at *
     · simp only [hs, isNMC, reduceCtorEq] at *
     · first
       | exact Or.inr ⟨hs, isSome_of ‹_›, inline_remove_count_le _ _ _ rfl _ ‹_› ‹_›⟩
       | simp only [hs, isNMC, not_true_eq_false] at *)))

/-- `d_res` (`PanicFreedom/ValidationBase.lean`) for a postcondition other than `True`: the `Err`
of a `?` satisfies it (it only constrains `Ok` results). -/
macro "d_res_post" : tactic => `(tactic| (
  rename_i h
  first
    | (cases h; exact ⟨_, rfl, by hax_mvcgen <;> simp [Aeneas.Std.PostCond.ok]⟩)
    | (obtain ⟨_, rfl⟩ := tryCF_break h; exact ⟨_, rfl, by hax_mvcgen <;> simp [Aeneas.Std.PostCond.ok]⟩)
    | (revert h
       split <;> intro h <;> cases h
       exact ⟨_, rfl, by hax_mvcgen <;> simp [Aeneas.Std.PostCond.ok]⟩)))

/-- `d_vc` (`PanicFreedom/ValidationClosures.lean`) with `d_res_post`. -/
macro "d_vc_post" : tactic => `(tactic| (repeat' (first
  | assumption
  | (subst_vars; exact PublicGroup.WF.treesync (by assumption))
  | apply And.intro
  | d_iter | d_res_post | d_total_atom)))

/-- Functional correctness of the stateless checks: whenever `validate_commit` accepts the commit
(returns `Ok`), the checks of `CommitChecks` hold. Same hypotheses as the panic-freedom theorem
`validate_commit.pf` (`PanicFreedom/Top.lean`), whose proof script it follows. -/
theorem group.public_group.staged_commit.PublicGroup.validate_commit.checks
  {T0 : Type _}
  (inst : openmls_traits.crypto.OpenMlsCrypto T0)
  (self : group.public_group.PublicGroup)
  (mls_content : framing.mls_auth_content.AuthenticatedContent)
  (crypto : T0)
  (lifetime_policy : group.mls_group.creation.LeafNodeLifetimePolicy)
  (hH : CryptoHashTotal inst crypto)
  (hP : CommitSerOn mls_content) (hWF : PublicGroup.WF self) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit inst self mls_content crypto lifetime_policy
  ⦃ ⇓ r => ⌜ ∀ x, r = .Ok x → CommitChecks self mls_content ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit
  simp only [sender_eq_nmc]
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc_post
  all_goals (try (subst_vars; apply hP; symm; assumption))
  all_goals close_checks

end openmls
