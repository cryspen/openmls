/- Codec: `tls_serialized_len` panic freedom, part 2: the types that contain extensions and the
proposal chain.

The hand-written `Extension::tls_serialized_len` (`openmls/src/extensions/codec.rs`) computes
`2 + vlbytes_len_len(data_len) + data_len` with plain `usize` `+`: it overflows only when the
extension data is within 10 bytes of 2^64. Real values (decoded vectors have fewer than 2^30
bytes) never do. The hypotheses below state it per value: `ExtDataLenLe e` (the data length is at
most 2^32), propagated by `*SizeOK` through every caller whose size contains an `Extension`.
`Proposal::tls_serialized_len` also adds with plain `+` (`type_len + body_len`); `ProposalBodyLenOK`
says the body length returns and is at most 2^30. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.Std.TlsCodec
import OpenmlsFull.Verification.PanicFreedom.CodecSize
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

/-! ## Hypotheses (per value) -/

/-- The data length of an extension (the `match` of `Extension::tls_serialized_len`). -/
def ExtDataLen (self : extensions.Extension) : RustM Std.Usize := do
  match self with
  | extensions.Extension.ApplicationId e =>
    extensions.application_id_extension.ApplicationIdExtension.Insts.Tls_codecSize.tls_serialized_len e
  | extensions.Extension.RatchetTree e =>
    extensions.ratchet_tree_extension.RatchetTreeExtension.Insts.Tls_codecSize.tls_serialized_len e
  | extensions.Extension.RequiredCapabilities e =>
    extensions.required_capabilities.RequiredCapabilitiesExtension.Insts.Tls_codecSize.tls_serialized_len e
  | extensions.Extension.ExternalPub e =>
    extensions.external_pub_extension.ExternalPubExtension.Insts.Tls_codecSize.tls_serialized_len e
  | extensions.Extension.ExternalSenders e =>
    tls_codec.alloc.vec.Vec.Insts.Tls_codecSize.tls_serialized_len
      extensions.external_sender_extension.ExternalSender.Insts.Tls_codecSize e
  | extensions.Extension.LastResort e =>
    extensions.last_resort.LastResortExtension.Insts.Tls_codecSize.tls_serialized_len e
  | extensions.Extension.Unknown _ e => alloc.vec.Vec.len e

/-- Hypothesis: the data of the extension `e` has at most 2^30 bytes (any returned length). -/
def ExtDataLenLe (e : extensions.Extension) : Prop :=
  ∀ n, ExtDataLen e = ok n → n.val ≤ 2 ^ 30

/-- Hypothesis: every extension of the `Extensions` satisfies `ExtDataLenLe`. -/
def ExtensionsSizeOK {T : Type _} (x : extensions.Extensions T) : Prop :=
  ∀ e ∈ (x.unique : Slice extensions.Extension).val, ExtDataLenLe e

def LeafNodePayloadSizeOK (p : treesync.node.leaf_node.LeafNodePayload) : Prop :=
  ExtensionsSizeOK p.extensions

def LeafNodeSizeOK (l : treesync.node.leaf_node.LeafNode) : Prop := LeafNodePayloadSizeOK l.payload

def KeyPackageTbsSizeOK (t : key_packages.KeyPackageTbs) : Prop :=
  LeafNodeSizeOK t.leaf_node ∧ ExtensionsSizeOK t.extensions

def KeyPackageSizeOK (k : key_packages.KeyPackage) : Prop := KeyPackageTbsSizeOK k.payload

def AddProposalSizeOK (a : messages.proposals.AddProposal) : Prop := KeyPackageSizeOK a.key_package

def UpdateProposalSizeOK (u : messages.proposals.UpdateProposal) : Prop := LeafNodeSizeOK u.leaf_node

def ReInitProposalSizeOK (r : messages.proposals.ReInitProposal) : Prop := ExtensionsSizeOK r.extensions

def GroupContextExtensionProposalSizeOK (g : messages.proposals.GroupContextExtensionProposal) : Prop :=
  ExtensionsSizeOK g.extensions

/-- The body length of a `Proposal` (the `match` of `Proposal::tls_serialized_len`). -/
def ProposalBodyLen (self : messages.proposals.Proposal) : RustM Std.Usize := do
  match self with
  | messages.proposals.Proposal.Add p =>
    tls_codec.Box.Insts.Tls_codecSize.tls_serialized_len
      messages.proposals.AddProposal.Insts.Tls_codecSize p
  | messages.proposals.Proposal.Update p =>
    tls_codec.Box.Insts.Tls_codecSize.tls_serialized_len
      messages.proposals.UpdateProposal.Insts.Tls_codecSize p
  | messages.proposals.Proposal.Remove p =>
    tls_codec.Box.Insts.Tls_codecSize.tls_serialized_len
      messages.proposals.RemoveProposal.Insts.Tls_codecSize p
  | messages.proposals.Proposal.PreSharedKey p =>
    tls_codec.Box.Insts.Tls_codecSize.tls_serialized_len
      messages.proposals.PreSharedKeyProposal.Insts.Tls_codecSize p
  | messages.proposals.Proposal.ReInit p =>
    tls_codec.Box.Insts.Tls_codecSize.tls_serialized_len
      messages.proposals.ReInitProposal.Insts.Tls_codecSize p
  | messages.proposals.Proposal.ExternalInit p =>
    tls_codec.Box.Insts.Tls_codecSize.tls_serialized_len
      messages.proposals.ExternalInitProposal.Insts.Tls_codecSize p
  | messages.proposals.Proposal.GroupContextExtensions p =>
    tls_codec.Box.Insts.Tls_codecSize.tls_serialized_len
      messages.proposals.GroupContextExtensionProposal.Insts.Tls_codecSize p
  | messages.proposals.Proposal.SelfRemove => ok 0#usize
  | messages.proposals.Proposal.Custom p =>
    do
    let s ← messages.proposals.CustomProposal.impl.payload p
    tls_codec.Shared0Slice.Insts.Tls_codecSize.tls_serialized_len
      tls_codec.U8.Insts.Tls_codecSize s

/-- Hypothesis: the body of the proposal `p` has a length (it returns) of at most 2^30 bytes. -/
def ProposalBodyLenOK (p : messages.proposals.Proposal) : Prop :=
  ∃ n, ProposalBodyLen p = ok n ∧ n.val ≤ 2 ^ 30

/-! ## Helpers -/

@[spec] theorem Ciphersuite_size_pf (x : openmls_traits.types.Ciphersuite) :
    ⦃ ⌜ True ⌝ ⦄ openmls_traits.types.Ciphersuite.Insts.Tls_codecSize.tls_serialized_len x
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold openmls_traits.types.Ciphersuite.Insts.Tls_codecSize.tls_serialized_len
  hax_mvcgen

/-- `usize` has at least 32 bits (both platforms of `System.Platform.numBits`): no 64-bit axiom. -/
theorem usize_max_ge' : 2 ^ 32 - 1 ≤ UScalar.max UScalarTy.Usize := by
  rw [UScalar.max_def]
  have := System.Platform.numBits_eq
  simp only [UScalarTy.numBits]
  rcases this with h | h <;> rw [h] <;> norm_num

@[spec] theorem vlbytes_len_len.spec_le (n : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ extensions.codec.vlbytes_len_len n ⦃ ⇓ r => ⌜ r.val ≤ 8 ⌝ ⦄ := by
  unfold extensions.codec.vlbytes_len_len
  hax_mvcgen <;> scalar_tac

theorem ExtDataLen.total (e : extensions.Extension) :
    ⦃ ⌜ True ⌝ ⦄ ExtDataLen e ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  cases e with
  | ExternalSenders v =>
    unfold ExtDataLen
    exact alloc.vec.Vec.size_pf_on _ v (fun x _ =>
      extensions.external_sender_extension.ExternalSender.Insts.Tls_codecSize.tls_serialized_len.pf x)
  | _ => unfold ExtDataLen; hax_mvcgen

theorem ExtDataLen.spec_le (e : extensions.Extension) (h : ExtDataLenLe e) :
    ⦃ ⌜ True ⌝ ⦄ ExtDataLen e ⦃ ⇓ r => ⌜ r.val ≤ 2 ^ 30 ⌝ ⦄ := by
  obtain ⟨n, hn, -⟩ := triple_iff_exists_ok.mp (ExtDataLen.total e)
  exact triple_iff_exists_ok.mpr ⟨n, hn, h n hn⟩

theorem ProposalBodyLen.spec_le (p : messages.proposals.Proposal) (h : ProposalBodyLenOK p) :
    ⦃ ⌜ True ⌝ ⦄ ProposalBodyLen p ⦃ ⇓ r => ⌜ r.val ≤ 2 ^ 30 ⌝ ⦄ := by
  obtain ⟨n, hn, hle⟩ := h
  exact triple_iff_exists_ok.mpr ⟨n, hn, hle⟩

@[spec] theorem extensions.Extension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.Extension) (h : ExtDataLenLe self) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hd := ExtDataLen.spec_le self h
  have e : extensions.Extension.Insts.Tls_codecSize.tls_serialized_len self =
      (do let extension_data_len ← ExtDataLen self
          let vlbytes_len_len ← extensions.codec.vlbytes_len_len extension_data_len
          let i ← 2#usize + vlbytes_len_len
          i + extension_data_len) := rfl
  rw [e]
  mvcgen [hd]
  have hm := usize_max_ge'
  all_goals scalar_tac

@[spec] theorem extensions.Extensions.Insts.Tls_codecSize.tls_serialized_len.pf
  {T : Type _}
  (self : extensions.Extensions T) (h : ExtensionsSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  extensions.Extensions.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold extensions.Extensions.Insts.Tls_codecSize.tls_serialized_len
  exact alloc.vec.Vec.size_pf_on _ self.unique (fun x hx =>
    extensions.Extension.Insts.Tls_codecSize.tls_serialized_len.pf x (h x hx))

@[spec] theorem treesync.node.leaf_node.LeafNodePayload.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : treesync.node.leaf_node.LeafNodePayload) (h : LeafNodePayloadSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNodePayload.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have he := extensions.Extensions.Insts.Tls_codecSize.tls_serialized_len.pf self.extensions h
  unfold treesync.node.leaf_node.LeafNodePayload.Insts.Tls_codecSize.tls_serialized_len
  mvcgen [he]
  all_goals first | exact h.1 | exact h.2 | exact h

@[spec] theorem Shared0LeafNodePayload.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : treesync.node.leaf_node.LeafNodePayload) (h : LeafNodePayloadSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0LeafNodePayload.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0LeafNodePayload.Insts.Tls_codecSize.tls_serialized_len
  exact treesync.node.leaf_node.LeafNodePayload.Insts.Tls_codecSize.tls_serialized_len.pf self h

@[spec] theorem treesync.node.leaf_node.LeafNode.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : treesync.node.leaf_node.LeafNode) (h : LeafNodeSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have he := treesync.node.leaf_node.LeafNodePayload.Insts.Tls_codecSize.tls_serialized_len.pf self.payload h
  unfold treesync.node.leaf_node.LeafNode.Insts.Tls_codecSize.tls_serialized_len
  mvcgen [he]
  all_goals first | exact h.1 | exact h.2 | exact h

@[spec] theorem Shared0LeafNode.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : treesync.node.leaf_node.LeafNode) (h : LeafNodeSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0LeafNode.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0LeafNode.Insts.Tls_codecSize.tls_serialized_len
  exact treesync.node.leaf_node.LeafNode.Insts.Tls_codecSize.tls_serialized_len.pf self h

@[spec] theorem key_packages.KeyPackageTbs.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : key_packages.KeyPackageTbs) (h : KeyPackageTbsSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.KeyPackageTbs.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hl := treesync.node.leaf_node.LeafNode.Insts.Tls_codecSize.tls_serialized_len.pf self.leaf_node h.1
  have he := extensions.Extensions.Insts.Tls_codecSize.tls_serialized_len.pf self.extensions h.2
  unfold key_packages.KeyPackageTbs.Insts.Tls_codecSize.tls_serialized_len
  mvcgen [hl, he]
  all_goals first | exact h.1 | exact h.2 | exact h

@[spec] theorem Shared0KeyPackageTbs.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : key_packages.KeyPackageTbs) (h : KeyPackageTbsSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0KeyPackageTbs.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0KeyPackageTbs.Insts.Tls_codecSize.tls_serialized_len
  exact key_packages.KeyPackageTbs.Insts.Tls_codecSize.tls_serialized_len.pf self h

@[spec] theorem key_packages.KeyPackage.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : key_packages.KeyPackage) (h : KeyPackageSizeOK self) :
  ⦃ ⌜ True ⌝ ⦄
  key_packages.KeyPackage.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hp := key_packages.KeyPackageTbs.Insts.Tls_codecSize.tls_serialized_len.pf self.payload h
  unfold key_packages.KeyPackage.Insts.Tls_codecSize.tls_serialized_len
  mvcgen [hp]
  all_goals first | exact h.1 | exact h.2 | exact h

end openmls
