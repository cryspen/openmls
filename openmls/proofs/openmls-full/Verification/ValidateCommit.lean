/- The hax contract of `PublicGroup::validate_commit` (`group/public_group/staged_commit.rs`):
its generated obligation `validate_commit.spec.proof`, from the panic-freedom theorem
`validate_commit.pf` (`PanicFreedom/Top.lean`) and the functional theorem
`validate_commit.checks` (`ValidateCommitChecks.lean`).

Precondition. The Rust `requires` is `self.treesync().tree().spec_well_formed() &&
spec_commit_serialize_bounded(mls_content)` (both spec-only functions, `#[cfg(hax)]`). Its
`.holds` (the precondition evaluates to `ok true`) gives the hypotheses of `validate_commit.pf`:
* `ABinaryTree::spec_well_formed` returns `true` iff `ABinaryTree.WF` (`PanicFreedom/TreeWF.lean`),
  hence `PublicGroup.WF self`;
* `spec_commit_serialize_bounded` returns `true` only if `CommitSerOn mls_content` (its loop
  returns, so every inline proposal's serialization returns, with at most 2^30 bytes);
* `CryptoHashTotal` comes from the `OpenMlsCrypto.Lawful` hypothesis of the generated statement
  (its field `hash_total`, `CryptoHashTotal.of_lawful`).

Postcondition. `!result.is_ok() || (...)`: on an `Ok`, each Rust spec function evaluates to
`true` when the corresponding conjunct of `CommitChecks` holds (`spec_*_true` below). -/
import OpenmlsFull.Verification.HaxLemmas
import OpenmlsFull.Verification.ValidateCommitChecks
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

/-! ## `ABinaryTree::spec_well_formed` decides `ABinaryTree.WF` -/

theorem ABinaryTree.spec_well_formed_spec {L P1 : Type _} (i1 : core.clone.Clone L)
    (i2 : core.fmt.Debug L) (i3 : core.default.Default L) (i4 : core.clone.Clone P1)
    (i5 : core.fmt.Debug P1) (i6 : core.default.Default P1)
    (t : binary_tree.array_representation.tree.ABinaryTree L P1) :
    ⦃ ⌜ True ⌝ ⦄
    binary_tree.array_representation.tree.ABinaryTree.spec_well_formed i1 i2 i3 i4 i5 i6 t
    ⦃ ⇓ b => ⌜ b = true → ABinaryTree.WF t ⌝ ⦄ := by
  unfold binary_tree.array_representation.tree.ABinaryTree.spec_well_formed
    binary_tree.array_representation.treemath.MAX_TREE_SIZE
  hax_mvcgen
  all_goals (try simp_all [ABinaryTree.WF])
  all_goals (try omega)
  all_goals (try scalar_tac)
  all_goals
    rename_i hl
    have := congrArg UScalar.val hl
    simp only [Slice.len_val] at this
    simp [U32.size, U32.numBits, MAX_TREE_SIZE_val] at *
    omega

/-! ## `spec_commit_serialize_bounded` returning `true` gives `CommitSerOn` -/

theorem spec_proposals_serialize_bounded_loop_true :
    ∀ (l : List messages.proposals.ProposalOrRef)
      (it : core.slice.iter.Iter messages.proposals.ProposalOrRef),
      (it : Slice messages.proposals.ProposalOrRef).val = l →
      group.public_group.staged_commit.spec_proposals_serialize_bounded_loop it = ok true →
      ProposalSerOn l := by
  intro l
  induction l with
  | nil => intro _ _ _ p hp; cases hp
  | cons x xs ih =>
    intro it hit h
    obtain ⟨s', hn, hs'⟩ := slice_iter_next_cons it x xs hit
    unfold group.public_group.staged_commit.spec_proposals_serialize_bounded_loop at h
    rw [loop_unfold] at h
    obtain ⟨cf, hcf, h⟩ := RustM.bind_eq_ok.1 h
    unfold group.public_group.staged_commit.spec_proposals_serialize_bounded_loop.body at hcf
    rw [hn] at hcf
    have hrest : group.public_group.staged_commit.spec_proposals_serialize_bounded_loop s' = ok true →
        ProposalSerOn xs := ih s' hs'
    unfold group.public_group.staged_commit.spec_proposals_serialize_bounded_loop at hrest
    cases x with
    | Reference r =>
      simp only [bind_ok] at hcf
      simp at hcf
      subst hcf
      intro p hp
      simp only [List.mem_cons, reduceCtorEq, false_or] at hp
      exact hrest h p hp
    | Proposal q =>
      simp only [bind_ok] at hcf
      simp at hcf
      obtain ⟨r, hr, hcf⟩ := RustM.bind_eq_ok.1 hcf
      have key : cf = cont s' ∧ ∀ v : alloc.vec.Vec Std.U8, r = core.result.Result.Ok v →
          (v : Slice Std.U8).val.length ≤ 2 ^ 30 := by
        cases r with
        | Err e => simp at hcf; exact ⟨hcf.symm, fun v hv => by cases hv⟩
        | Ok v =>
          simp only [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, bind_ok] at hcf
          by_cases hb : 1073741824 < (Slice.len (v : Slice Std.U8)).val
          · simp only [hb, ite_true] at hcf
            simp at hcf; subst hcf; simp at h
          · simp only [hb, ite_false] at hcf
            simp at hcf; subst hcf
            refine ⟨rfl, fun w hw => ?_⟩
            cases hw
            simp only [Slice.len_val, Slice.length] at hb
            omega
      obtain ⟨rfl, hb⟩ := key
      intro p hp
      simp only [List.mem_cons, messages.proposals.ProposalOrRef.Proposal.injEq] at hp
      rcases hp with rfl | hp
      · exact ⟨r, hr, hb⟩
      · exact hrest h p hp

theorem spec_commit_serialize_bounded_true
    (mls_content : framing.mls_auth_content.AuthenticatedContent)
    (h : group.public_group.staged_commit.spec_commit_serialize_bounded mls_content = ok true) :
    CommitSerOn mls_content := by
  intro c hc
  unfold group.public_group.staged_commit.spec_commit_serialize_bounded
    framing.mls_auth_content.AuthenticatedContent.impl.content at h
  simp only [bind_ok, hc, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref] at h
  unfold group.public_group.staged_commit.spec_proposals_serialize_bounded core.slice.Slice.iter at h
  simp only [rust_primitives.sequence.seq_from_slice, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_ok] at h
  exact spec_proposals_serialize_bounded_loop_true _ _ rfl h

/-! ## The spec functions of the postcondition evaluate to `true` under `CommitChecks` -/

theorem is_remove_eq (p : messages.proposals.Proposal) :
    messages.proposals.Proposal.is_remove p = ok (isInlineRemove (.Proposal p)) := by
  cases p <;> simp [messages.proposals.Proposal.is_remove, isInlineRemove]

theorem spec_at_most_one_inline_remove_loop_true :
    ∀ (l : List messages.proposals.ProposalOrRef)
      (it : core.slice.iter.Iter messages.proposals.ProposalOrRef) (seen : Bool),
      (it : Slice messages.proposals.ProposalOrRef).val = l →
      (l.filter isInlineRemove).length + (if seen then 1 else 0) ≤ 1 →
      group.public_group.staged_commit.spec_at_most_one_inline_remove_loop it seen = ok true := by
  intro l
  induction l with
  | nil =>
    intro it seen hit _
    unfold group.public_group.staged_commit.spec_at_most_one_inline_remove_loop
    rw [loop_unfold]
    simp [group.public_group.staged_commit.spec_at_most_one_inline_remove_loop.body,
      slice_iter_next_nil it hit]
  | cons x xs ih =>
    intro it seen hit hc
    obtain ⟨s', hn, hs'⟩ := slice_iter_next_cons it x xs hit
    have hrest := fun seen' => ih s' seen' hs'
    unfold group.public_group.staged_commit.spec_at_most_one_inline_remove_loop at hrest ⊢
    rw [loop_unfold]
    cases x with
    | Reference r =>
      have hb : group.public_group.staged_commit.spec_at_most_one_inline_remove_loop.body it seen =
          ok (.cont (s', seen)) := by
        simp [group.public_group.staged_commit.spec_at_most_one_inline_remove_loop.body, hn]
      dsimp only
      rw [hb]
      simpa using hrest seen (by cases seen <;> simp [isInlineRemove] at hc ⊢ <;> omega)
    | Proposal p =>
      cases hp : isInlineRemove (.Proposal p) with
      | false =>
        have hb : group.public_group.staged_commit.spec_at_most_one_inline_remove_loop.body it seen =
            ok (.cont (s', seen)) := by
          simp [group.public_group.staged_commit.spec_at_most_one_inline_remove_loop.body, hn,
            is_remove_eq, hp]
        dsimp only
        rw [hb]
        simpa using hrest seen (by cases seen <;> simp [hp] at hc ⊢ <;> omega)
      | true =>
        cases seen with
        | true => simp [hp] at hc
        | false =>
          have hb : group.public_group.staged_commit.spec_at_most_one_inline_remove_loop.body it
              false = ok (.cont (s', true)) := by
            simp [group.public_group.staged_commit.spec_at_most_one_inline_remove_loop.body, hn,
              is_remove_eq, hp]
          dsimp only
          rw [hb]
          simpa using hrest true (by simp [hp] at hc ⊢; omega)

theorem spec_at_most_one_inline_remove_true (s : Slice messages.proposals.ProposalOrRef)
    (h : (s.val.filter isInlineRemove).length ≤ 1) :
    group.public_group.staged_commit.spec_at_most_one_inline_remove s = ok true := by
  unfold group.public_group.staged_commit.spec_at_most_one_inline_remove core.slice.Slice.iter
  simp only [rust_primitives.sequence.seq_from_slice, bind_ok]
  exact spec_at_most_one_inline_remove_loop_true _ _ false rfl (by simpa using h)

/-- The postcondition of the hax contract evaluates to `true` on every result allowed by
`validate_commit.checks`. -/
theorem validate_commit_post_true {T0 : Type _}
    (inst : openmls_traits.crypto.OpenMlsCrypto T0) (self : group.public_group.PublicGroup)
    (mls_content : framing.mls_auth_content.AuthenticatedContent) (crypto : T0)
    (lifetime_policy : group.mls_group.creation.LeafNodeLifetimePolicy)
    (r : core.result.Result (messages.Commit × group.mls_group.proposal_store.ProposalQueue ×
      binary_tree.array_representation.treemath.LeafNodeIndex) group.errors.StageCommitError)
    (h : ∀ x, r = .Ok x → CommitChecks self mls_content) :
    group.public_group.staged_commit.PublicGroup.validate_commit.post inst self mls_content crypto
      lifetime_policy r = ok true := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.post
  cases r with
  | Err e => simp [core.result.Result.is_ok]
  | Ok x =>
    obtain ⟨he, c, hc, hs⟩ := h x rfl
    simp only [core.result.Result.is_ok, bind_ok, ite_true,
      framing.mls_auth_content.AuthenticatedContent.epoch,
      group.public_group.PublicGroup.impl.group_context, group.group_context.GroupContext.impl.epoch,
      group.GroupEpoch.Insts.CoreCmpPartialEqGroupEpoch.eq, he, decide_true,
      group.public_group.staged_commit.spec_is_commit,
      framing.mls_auth_content.AuthenticatedContent.impl.content, hc,
      framing.mls_auth_content.AuthenticatedContent.sender,
      group.public_group.staged_commit.spec_external_commit_has_path,
      group.public_group.staged_commit.spec_external_commit_at_most_one_remove]
    rcases hs with ⟨i, hi⟩ | ⟨hn, hp, hr⟩
    · simp [hi, group.public_group.staged_commit.spec_sender_can_commit]
    · obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.1 hp
      simpa [hn, group.public_group.staged_commit.spec_sender_can_commit,
        core.option.Option.is_some, hp', alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
        alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice]
        using spec_at_most_one_inline_remove_true _ hr

/-! ## The obligation -/

@[spec]
theorem group.public_group.staged_commit.PublicGroup.validate_commit.spec.proof
   {T0 : Type _} (openmls_traitscryptoOpenMlsCryptoInst :
  openmls_traits.crypto.OpenMlsCrypto T0)
  (self : group.public_group.PublicGroup)
  (mls_content : framing.mls_auth_content.AuthenticatedContent) (crypto : T0)
  (lifetime_policy : group.mls_group.creation.LeafNodeLifetimePolicy)
  (openmls_traitscryptoOpenMlsCryptoInstLawful :
  openmls_traits.crypto.OpenMlsCrypto.Lawful T0
  openmls_traitscryptoOpenMlsCryptoInst) :
  group.public_group.staged_commit.PublicGroup.validate_commit.spec
  openmls_traitscryptoOpenMlsCryptoInst self mls_content crypto lifetime_policy
  openmls_traitscryptoOpenMlsCryptoInstLawful
  := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.spec
  apply RustM.triple_of_pre
  intro hpre
  obtain ⟨a, hpre, ha⟩ := RustM.holds_bind hpre
  rw [RustM.holds_pure] at ha
  subst ha
  unfold group.public_group.staged_commit.PublicGroup.validate_commit.pre
    group.public_group.PublicGroup.impl.treesync treesync.TreeSync.impl.tree at hpre
  obtain ⟨b, hb, hwf⟩ := Aeneas.Std.triple_iff_exists_ok.1
    (ABinaryTree.spec_well_formed_spec
      treesync.treesync_node.TreeSyncLeafNode.Insts.CoreCloneClone
      treesync.treesync_node.TreeSyncLeafNode.Insts.CoreFmtDebug
      treesync.treesync_node.TreeSyncLeafNode.Insts.CoreDefaultDefault
      treesync.treesync_node.TreeSyncParentNode.Insts.CoreCloneClone
      treesync.treesync_node.TreeSyncParentNode.Insts.CoreFmtDebug
      treesync.treesync_node.TreeSyncParentNode.Insts.CoreDefaultDefault self.treesync.tree)
  simp only [bind_ok, hb] at hpre
  cases b with
  | false => simp at hpre
  | true =>
    simp only [ite_true] at hpre
    have hpf := group.public_group.staged_commit.PublicGroup.validate_commit.pf
      openmls_traitscryptoOpenMlsCryptoInst self mls_content crypto lifetime_policy
      (CryptoHashTotal.of_lawful openmls_traitscryptoOpenMlsCryptoInstLawful crypto)
      (spec_commit_serialize_bounded_true mls_content hpre) (hwf rfl)
    have hck := group.public_group.staged_commit.PublicGroup.validate_commit.checks
      openmls_traitscryptoOpenMlsCryptoInst self mls_content crypto lifetime_policy
      (CryptoHashTotal.of_lawful openmls_traitscryptoOpenMlsCryptoInstLawful crypto)
      (spec_commit_serialize_bounded_true mls_content hpre) (hwf rfl)
    obtain ⟨r, hr, -⟩ := Aeneas.Std.triple_iff_exists_ok.1 hpf
    obtain ⟨r', hr', hc⟩ := Aeneas.Std.triple_iff_exists_ok.1 hck
    rw [hr] at hr'
    simp only [ok.injEq] at hr'
    subst hr'
    refine Aeneas.Std.triple_iff_exists_ok.2 ⟨r, hr, ?_⟩
    exact RustM.holds_bind_iff.2 ⟨true,
      validate_commit_post_true _ self mls_content crypto lifetime_policy r hc,
      (RustM.holds_pure _).2 rfl⟩

end openmls
