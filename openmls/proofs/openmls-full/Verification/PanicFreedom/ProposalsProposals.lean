/- panic freedom of `messages/proposals.rs` (clones, sizes, `ProposalType`, `HashReference::from_raw_proposal`); `tls_serialize` codec impls are out of scope (T7). -/
import OpenmlsFull.Verification.PanicFreedom.ProposalsPsk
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

@[spec] theorem U16.Insts.CoreConvertFromProposalType.from.pf
  (value : messages.proposals.ProposalType) :
  ⦃ ⌜ True ⌝ ⦄
  U16.Insts.CoreConvertFromProposalType.from value
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold U16.Insts.CoreConvertFromProposalType.from
  pf_q

@[spec] theorem messages.proposals.ProposalType.Insts.CoreConvertFromU16.from.pf
  (value : Std.U16) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ProposalType.Insts.CoreConvertFromU16.from value
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.ProposalType.Insts.CoreConvertFromU16.from
  pf_q

@[spec] theorem messages.proposals.ProposalType.Insts.CoreCmpPartialEqProposalType.eq.pf
  (self : messages.proposals.ProposalType)
  (other : messages.proposals.ProposalType) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ProposalType.Insts.CoreCmpPartialEqProposalType.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.ProposalType.Insts.CoreCmpPartialEqProposalType.eq
  pf_q

@[spec] theorem messages.proposals.CustomProposal.impl.payload.pf
  (self : messages.proposals.CustomProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.CustomProposal.impl.payload self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.CustomProposal.impl.payload
  pf_q

@[spec] theorem messages.proposals.CustomProposal.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.CustomProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.CustomProposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.CustomProposal.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.ExternalInitProposal.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.ExternalInitProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ExternalInitProposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.ExternalInitProposal.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.ReInitProposal.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.ReInitProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ReInitProposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.ReInitProposal.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.PreSharedKeyProposal.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.PreSharedKeyProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.PreSharedKeyProposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.PreSharedKeyProposal.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.RemoveProposal.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.RemoveProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.RemoveProposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.RemoveProposal.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.GroupContextExtensionProposal.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.GroupContextExtensionProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.GroupContextExtensionProposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.GroupContextExtensionProposal.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.UpdateProposal.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.UpdateProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.UpdateProposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.UpdateProposal.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.AddProposal.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.AddProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.AddProposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.AddProposal.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.Proposal.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.Proposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.Proposal.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.Proposal.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.ProposalOrRef.Insts.CoreCloneClone.clone.pf
  (self : messages.proposals.ProposalOrRef) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ProposalOrRef.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.ProposalOrRef.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem messages.proposals.ProposalOrRef.as_proposal.pf
  (self : messages.proposals.ProposalOrRef) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ProposalOrRef.as_proposal self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.ProposalOrRef.as_proposal
  pf_q

@[spec] theorem messages.proposals.Proposal.as_remove.pf
  (self : messages.proposals.Proposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.Proposal.as_remove self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.Proposal.as_remove
  pf_q

@[spec] theorem messages.proposals.ProposalType.is_default.pf
  (self : messages.proposals.ProposalType) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ProposalType.is_default self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.ProposalType.is_default
  pf_q

@[spec] theorem messages.proposals.Proposal.is_type.pf
  (self : messages.proposals.Proposal)
  (proposal_type : messages.proposals.ProposalType) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.Proposal.is_type self proposal_type
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.Proposal.is_type
  pf_q

@[spec] theorem messages.proposals.ProposalOrRefType.Insts.CoreCmpPartialEqProposalOrRefType.eq.pf
  (self : messages.proposals.ProposalOrRefType)
  (other : messages.proposals.ProposalOrRefType) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ProposalOrRefType.Insts.CoreCmpPartialEqProposalOrRefType.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.ProposalOrRefType.Insts.CoreCmpPartialEqProposalOrRefType.eq
  pf_q

@[spec] theorem messages.proposals.HashReference.from_raw_proposal.pf
  {T0 : Type _}
  (openmls_traitscryptoOpenMlsCryptoInst : openmls_traits.crypto.OpenMlsCrypto T0)
  (ciphersuite1 : openmls_traits.types.Ciphersuite)
  (crypto : T0)
  (proposal : messages.proposals.Proposal)
  (hhash : CryptoHashTotal openmls_traitscryptoOpenMlsCryptoInst crypto)
  (hp : ProposalSerBounded proposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.HashReference.from_raw_proposal openmls_traitscryptoOpenMlsCryptoInst ciphersuite1 crypto proposal
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.HashReference.from_raw_proposal
  pf_q
  have hm := usize_max_ge
  all_goals (try (subst_vars; simp_all [tls_codec.tryCF]; omega))

@[spec] theorem messages.proposals.Proposal.is_remove.pf
  (self : messages.proposals.Proposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.Proposal.is_remove self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.Proposal.is_remove
  pf_q

/-- The derived `Clone` of `ProposalOrRef` returns its argument: the derived clones are structural,
and the cycle-broken `KeyPackage` / `LeafNode` clones are the identity (T6 axioms). Used by
`validate_commit` to carry `CommitSerOn` through the `to_vec` copy of the commit's proposals. -/
theorem messages.proposals.ProposalOrRef.Insts.CoreCloneClone.clone.eq
    (x : messages.proposals.ProposalOrRef) :
    messages.proposals.ProposalOrRef.Insts.CoreCloneClone.clone x = ok x := by
  have hpsk : ∀ p : schedule.psk.PreSharedKeyId,
      schedule.psk.PreSharedKeyId.Insts.CoreCloneClone.clone p = ok p := by
    intro ⟨psk, n⟩
    cases psk <;>
      simp [schedule.psk.PreSharedKeyId.Insts.CoreCloneClone.clone,
        schedule.psk.Psk.Insts.CoreCloneClone.clone, schedule.psk.ExternalPsk.Insts.CoreCloneClone.clone,
        schedule.psk.ResumptionPsk.Insts.CoreCloneClone.clone,
        schedule.psk.ResumptionPskUsage.Insts.CoreCloneClone.clone,
        group.GroupId.Insts.CoreCloneClone.clone, group.GroupEpoch.Insts.CoreCloneClone.clone,
        vlbytes_clone_eq]
  rcases x with p | r
  · cases p <;>
      simp [messages.proposals.ProposalOrRef.Insts.CoreCloneClone.clone,
        messages.proposals.Proposal.Insts.CoreCloneClone.clone,
        messages.proposals.AddProposal.Insts.CoreCloneClone.clone,
        messages.proposals.UpdateProposal.Insts.CoreCloneClone.clone,
        messages.proposals.RemoveProposal.Insts.CoreCloneClone.clone,
        messages.proposals.PreSharedKeyProposal.Insts.CoreCloneClone.clone,
        messages.proposals.ReInitProposal.Insts.CoreCloneClone.clone,
        messages.proposals.ExternalInitProposal.Insts.CoreCloneClone.clone,
        messages.proposals.GroupContextExtensionProposal.Insts.CoreCloneClone.clone,
        messages.proposals.CustomProposal.Insts.CoreCloneClone.clone,
        binary_tree.array_representation.treemath.LeafNodeIndex.Insts.CoreCloneClone.clone,
        group.GroupId.Insts.CoreCloneClone.clone, versions.ProtocolVersion.Insts.CoreCloneClone.clone,
        openmls_traits.types.Ciphersuite.Insts.CoreCloneClone.clone,
        KeyPackage.clone_ok, LeafNode.clone_ok, Extensions.clone_eq, Extension.clone_eq,
        core.U16.Insts.CoreCloneClone.clone, vlbytes_clone_eq, vec_u8_clone_eq, hpsk]
  · simp [messages.proposals.ProposalOrRef.Insts.CoreCloneClone.clone,
      ciphersuite.hash_ref.HashReference.Insts.CoreCloneClone.clone, vlbytes_clone_eq]

end openmls
