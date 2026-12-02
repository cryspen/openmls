/- The top theorem: panic freedom of `PublicGroup::validate_commit`.

`PublicGroup::validate_commit` (`group/public_group/staged_commit.rs`) never panics and always
terminates, for ANY commit content, sender and lifetime policy, provided (all defined, with the
reason why real inputs satisfy them, in `Assumptions/TrustBase.lean`, which has the full table):
* `CryptoHashTotal inst crypto` (T1): the crypto provider's `hash` returns;
* `CommitSerOn mls_content` (T7a, per value): serializing each inline proposal of the commit
  returns, with at most 2^30 bytes;
* `PublicGroup.WF self` (`PanicFreedom/TreeWF.lean`): the ratchet tree has at most `MAX_TREE_SIZE` nodes and
  one more leaf than parents (the invariant of every tree that openmls builds).
No instance-totality hypothesis is needed: the only generic instance is the crypto provider
(covered by `CryptoHashTotal`); every other instance is a concrete openmls/std one, proved total.
T7b (serializing a `HashReferenceInput` returns) is proved
(`PanicFreedom/CodecHashRef.lean`), not assumed.
The hax contract of `validate_commit` (`staged_commit.rs`) states the same theorem in Rust; its
generated obligation `validate_commit.spec.proof` is proved from this one in
`Verification/ValidateCommit.lean`. -/
import OpenmlsFull.Verification.PanicFreedom.ValidationCommit
import OpenmlsFull.Verification.PanicFreedom.ValidationStaged
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
set_option mvcgen.warning false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 4000000
namespace openmls

/-- `to_vec` of the commit's proposals is a copy (the `ProposalOrRef` clone is the identity). -/
@[spec high] theorem to_vec_proposalOrRef_spec (s : Slice messages.proposals.ProposalOrRef) :
    ⦃ ⌜ True ⌝ ⦄ alloc.slice.Slice.to_vec messages.proposals.ProposalOrRef.Insts.CoreCloneClone s
    ⦃ ⇓ r => ⌜ (r : Slice messages.proposals.ProposalOrRef) = s ⌝ ⦄ :=
  alloc.slice.Slice.to_vec_spec _ s (fun x => by
    simp only [messages.proposals.ProposalOrRef.Insts.CoreCloneClone,
      messages.proposals.ProposalOrRef.Insts.CoreCloneClone.clone.eq]
    exact Aeneas.Std.triple_post_eq_iff_eq.2 rfl)

/-- Top theorem: panic freedom of `PublicGroup::validate_commit`. -/
@[spec] theorem group.public_group.staged_commit.PublicGroup.validate_commit.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (self : group.public_group.PublicGroup)
  (mls_content : framing.mls_auth_content.AuthenticatedContent)
  (crypto : T0)
  (lifetime_policy : group.mls_group.creation.LeafNodeLifetimePolicy)
  (hH : CryptoHashTotal openmls_traitscryptoOpenMlsCryptoInst crypto)
  (hP : CommitSerOn mls_content) (hWF : PublicGroup.WF self) :
  ⦃ ⌜ True ⌝ ⦄
  group.public_group.staged_commit.PublicGroup.validate_commit openmls_traitscryptoOpenMlsCryptoInst self mls_content crypto lifetime_policy
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.public_group.staged_commit.PublicGroup.validate_commit
  d_unfold_cmp
  d_log
  hax_mvcgen
  all_goals d_vc
  -- the inline proposals passed to `from_committed_proposals` are the commit's (restricted T7a)
  all_goals (subst_vars; apply hP; symm; assumption)

end openmls
