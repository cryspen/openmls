/- Codec: `tls_serialized_len` panic freedom, part 3: the psk and proposal chain. The unconditional
ones (`LeafNodeIndex`, `GroupEpoch`, psk, `RemoveProposal`, ...) are re-proved here because they
are callees of the proposals that need a bound (`AddProposal`, `UpdateProposal`, `ReInitProposal`,
`GroupContextExtensionProposal`, `Proposal`); same statements as `PanicFreedom/TreeGroup.lean` and
`PanicFreedom/ProposalsPsk.lean`/`PanicFreedom/ProposalsProposals.lean`, drop those. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.Std.TlsCodec
import OpenmlsFull.Verification.PanicFreedom.CodecSize
import OpenmlsFull.Verification.PanicFreedom.CodecSizeExt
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

@[spec] theorem messages.proposals.Proposal.proposal_type.pf
  (self : messages.proposals.Proposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.Proposal.proposal_type self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.Proposal.proposal_type
  hax_mvcgen

@[spec] theorem binary_tree.array_representation.treemath.LeafNodeIndex.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  binary_tree.array_representation.treemath.LeafNodeIndex.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold binary_tree.array_representation.treemath.LeafNodeIndex.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0LeafNodeIndex.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : binary_tree.array_representation.treemath.LeafNodeIndex) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0LeafNodeIndex.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0LeafNodeIndex.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem group.GroupEpoch.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : group.GroupEpoch) :
  ⦃ ⌜ True ⌝ ⦄
  group.GroupEpoch.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.GroupEpoch.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0GroupEpoch.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : group.GroupEpoch) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0GroupEpoch.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0GroupEpoch.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem schedule.psk.ResumptionPskUsage.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : schedule.psk.ResumptionPskUsage) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ResumptionPskUsage.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ResumptionPskUsage.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem schedule.psk.ResumptionPsk.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : schedule.psk.ResumptionPsk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ResumptionPsk.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ResumptionPsk.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0ResumptionPsk.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : schedule.psk.ResumptionPsk) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0ResumptionPsk.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0ResumptionPsk.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem schedule.psk.ExternalPsk.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : schedule.psk.ExternalPsk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ExternalPsk.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ExternalPsk.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0ExternalPsk.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : schedule.psk.ExternalPsk) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0ExternalPsk.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0ExternalPsk.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem schedule.psk.Psk.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : schedule.psk.Psk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.Psk.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.Psk.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem schedule.psk.PreSharedKeyId.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : schedule.psk.PreSharedKeyId) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.PreSharedKeyId.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.PreSharedKeyId.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0PreSharedKeyId.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : schedule.psk.PreSharedKeyId) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0PreSharedKeyId.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0PreSharedKeyId.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem messages.proposals.PreSharedKeyProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.PreSharedKeyProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.PreSharedKeyProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.PreSharedKeyProposal.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0PreSharedKeyProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.PreSharedKeyProposal) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0PreSharedKeyProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0PreSharedKeyProposal.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem messages.proposals.ExternalInitProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.ExternalInitProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ExternalInitProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.ExternalInitProposal.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0ExternalInitProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.ExternalInitProposal) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0ExternalInitProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0ExternalInitProposal.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem messages.proposals.RemoveProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.RemoveProposal) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.RemoveProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.RemoveProposal.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem Shared0RemoveProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.RemoveProposal) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0RemoveProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0RemoveProposal.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

@[spec] theorem messages.proposals.AddProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.AddProposal) (h : AddProposalSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.AddProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hk := key_packages.KeyPackage.Insts.Tls_codecSize.tls_serialized_len.pf self.key_package h
  unfold messages.proposals.AddProposal.Insts.Tls_codecSize.tls_serialized_len
  mvcgen [hk]

@[spec] theorem Shared0AddProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.AddProposal) (h : AddProposalSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0AddProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0AddProposal.Insts.Tls_codecSize.tls_serialized_len
  exact messages.proposals.AddProposal.Insts.Tls_codecSize.tls_serialized_len.pf self h

@[spec] theorem messages.proposals.UpdateProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.UpdateProposal) (h : UpdateProposalSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.UpdateProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hk := treesync.node.leaf_node.LeafNode.Insts.Tls_codecSize.tls_serialized_len.pf self.leaf_node h
  unfold messages.proposals.UpdateProposal.Insts.Tls_codecSize.tls_serialized_len
  mvcgen [hk]

@[spec] theorem Shared0UpdateProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.UpdateProposal) (h : UpdateProposalSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0UpdateProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0UpdateProposal.Insts.Tls_codecSize.tls_serialized_len
  exact messages.proposals.UpdateProposal.Insts.Tls_codecSize.tls_serialized_len.pf self h

@[spec] theorem messages.proposals.ReInitProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.ReInitProposal) (h : ReInitProposalSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.ReInitProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hk := extensions.Extensions.Insts.Tls_codecSize.tls_serialized_len.pf self.extensions h
  unfold messages.proposals.ReInitProposal.Insts.Tls_codecSize.tls_serialized_len
  mvcgen [hk]

@[spec] theorem Shared0ReInitProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.ReInitProposal) (h : ReInitProposalSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0ReInitProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0ReInitProposal.Insts.Tls_codecSize.tls_serialized_len
  exact messages.proposals.ReInitProposal.Insts.Tls_codecSize.tls_serialized_len.pf self h

@[spec] theorem messages.proposals.GroupContextExtensionProposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.GroupContextExtensionProposal) (h : GroupContextExtensionProposalSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.GroupContextExtensionProposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold messages.proposals.GroupContextExtensionProposal.Insts.Tls_codecSize.tls_serialized_len
  exact extensions.Extensions.Insts.Tls_codecSize.tls_serialized_len.pf self.extensions h

@[spec] theorem messages.proposals.Proposal.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : messages.proposals.Proposal) (h : ProposalBodyLenOK self) :
  ⦃ ⌜ True ⌝ ⦄
  messages.proposals.Proposal.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hd := ProposalBodyLen.spec_le self h
  have hpt := messages.proposals.Proposal.proposal_type.pf self
  have e : messages.proposals.Proposal.Insts.Tls_codecSize.tls_serialized_len self =
      (do let pt ← messages.proposals.Proposal.proposal_type self
          let i ← messages.proposals.ProposalType.Insts.Tls_codecSize.tls_serialized_len pt
          let i1 ← ProposalBodyLen self
          i + i1) := rfl
  rw [e]
  mvcgen [hd, hpt]
  have hm := usize_max_ge'
  all_goals scalar_tac

end openmls
