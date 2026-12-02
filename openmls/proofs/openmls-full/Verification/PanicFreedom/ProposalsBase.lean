/- registers the `tls_codec` panic-freedom lemmas of the
TlsCodec project (`TlsCodec.Verification.PanicFreedom`) as `@[spec]`; the `pf_q` tactic (functions
with `?`); the trust-base hypotheses as specs: T1 `hash`, T7a `Proposal` serialization, T6 clones;
T7b (`HashReferenceInput` serialization, proved in `CodecHashRef.lean`). Imported by
`PanicFreedom/Proposals*.lean`. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import TlsCodec.Verification.PanicFreedom
import OpenmlsFull.Verification.PanicFreedom.CodecHashRef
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

attribute [spec] tls_codec.quic_vec.VLBytes.as_slice.spec.panic_freedom
attribute [spec] tls_codec.quic_vec.VLBytes.Insts.CoreCloneClone.clone_spec.panic_freedom
attribute [spec] tls_codec.quic_vec.VLBytes.Insts.CoreCmpPartialEqVLBytes.eq_spec.panic_freedom
attribute [spec] tls_codec.quic_vec.VLBytes.Insts.Tls_codecSize.tls_serialized_len_spec.panic_freedom
attribute [spec] tls_codec.quic_vec.VLByteSlice.Insts.Tls_codecSize.tls_serialized_len_spec.panic_freedom

/-- Standard finishing sequence for functions using `?` (see `ProposalsHashRef.lean`). -/
macro "pf_q" : tactic => `(tactic| (
  hax_mvcgen
  try_vcs
  all_goals (try simp only [PostCond.ok])
  all_goals (try simp only [result_branch_err, Aeneas.Std.bind_ok, result_from_residual_blanket'])
  all_goals (try mvcgen)
  try_vcs
  all_goals (try assumption)))

/-- T1 as a spec of `hash` (to be passed to `hax_mvcgen [hash_pf_of_total _ _ hhash]`). -/
@[spec] theorem hash_pf_of_total {T0 : Type _} (inst : openmls_traits.crypto.OpenMlsCrypto T0) (crypto : T0)
    (ht : openmls_traits.types.HashType) (d : Slice Std.U8) (h : CryptoHashTotal inst crypto) :
    ⦃ ⌜ True ⌝ ⦄ inst.hash crypto ht d ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := pf_of_ex_ok (h ht d)

/-- `ProposalSerOn` of the commit's inline proposals is `ProposalSerBounded` for each. -/
theorem ProposalSerOn.bounded {ps : List messages.proposals.ProposalOrRef} (h : ProposalSerOn ps)
    {p : messages.proposals.Proposal} (hp : messages.proposals.ProposalOrRef.Proposal p ∈ ps) :
    ProposalSerBounded p := h p hp

theorem ProposalSerOn.tail {x : messages.proposals.ProposalOrRef} {xs : List messages.proposals.ProposalOrRef}
    (h : ProposalSerOn (x :: xs)) : ProposalSerOn xs :=
  fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- T7b, proved (`CodecHashRef.lean`): serializing a `HashReferenceInput` returns. -/
@[spec] theorem hri_ser_pf (x : ciphersuite.hash_ref.HashReferenceInput) :
    ⦃ ⌜ True ⌝ ⦄ tls_codec.Serialize.tls_serialize_detached.default
      ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSerialize x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  pf_of_ex_ok (HashReferenceInput.ser_detached_ok x)

/-- Serialization of a bounded `Proposal`: returns, with the 2^30 bound on the output. -/
@[spec] theorem proposal_ser_pf (x : messages.proposals.Proposal) (h : ProposalSerBounded x) :
    ⦃ ⌜ True ⌝ ⦄ tls_codec.Serialize.tls_serialize_detached.default
      messages.proposals.Proposal.Insts.Tls_codecSerialize x
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → (v : Slice Std.U8).val.length ≤ 2 ^ 30 ⌝ ⦄ := by
  obtain ⟨r, hr, hb⟩ := h
  rw [hr]
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨r, rfl, hb⟩

/-! T6: the two cycle-broken clones that `validate_commit` reaches return (axioms of `TrustBase`), as specs. -/

@[spec] theorem KeyPackage.clone.pfC (x : key_packages.KeyPackage) :
    ⦃ ⌜ True ⌝ ⦄ key_packages.KeyPackage.Insts.CoreCloneClone.clone x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  rw [KeyPackage.clone_ok]; hax_mvcgen

@[spec] theorem LeafNode.clone.pfC (x : treesync.node.leaf_node.LeafNode) :
    ⦃ ⌜ True ⌝ ⦄ treesync.node.leaf_node.LeafNode.Insts.CoreCloneClone.clone x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  rw [LeafNode.clone_ok]; hax_mvcgen

theorem proposal_ref_label_len :
    (ciphersuite.hash_ref.PROPOSAL_REF_LABEL : Aeneas.Std.Array Std.U8 26#usize).val.length = 26 :=
  (ciphersuite.hash_ref.PROPOSAL_REF_LABEL).property

/-- `usize` has at least 32 bits (both platforms of `System.Platform.numBits`). -/
theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [Usize.max_def]
  have := System.Platform.numBits_eq
  simp only [Usize.numBits, UScalarTy.Usize_numBits_eq]
  rcases this with h | h <;> rw [h] <;> norm_num

end openmls
