/- Codec: T7b (serializing a `HashReferenceInput` returns) is a theorem, not a hypothesis.

The derived `TlsSerialize` / `TlsSize` impls of `HashReferenceInput {label: VLByteSlice, value:
VLBytes}` (`ciphersuite/hash_ref.rs`) satisfy the TlsCodec trait contracts `Size.Lawful` /
`Serialize.Lawful` (TlsCodec's derive tactics, from the fields' `Lawful` proofs of
`TlsCodec.Verification.ProofObligations`). The contract of `tls_serialize_detached` has a trivial
`requires`, so serialization returns for EVERY input (no length bound is needed). Imported by
`ProposalsBase.lean` (spec `hri_ser_pf`). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Assumptions.TrustBase
import TlsCodec.Verification.ProofObligations
import TlsCodec.Verification.Derive.Std
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option hax_mvcgen.warnings false
set_option linter.deprecated.syntax false
namespace openmls
open tls_codec tls_codec.Derive

theorem ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSize.Lawful :
    tls_codec.Size.Lawful ciphersuite.hash_ref.HashReferenceInput
      ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSize := by
  derive_size_lawful [ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSize.tls_serialized_len]
    [tls_codec.quic_vec.VLByteSlice.Insts.Tls_codecSize.Lawful,
      tls_codec.quic_vec.VLBytes.Insts.Tls_codecSize.Lawful]

theorem ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSerialize.Lawful :
    tls_codec.Serialize.Lawful ciphersuite.hash_ref.HashReferenceInput
      ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSerialize := by
  derive_ser_std_lawful ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSize.Lawful
    [ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSerialize.tls_serialize,
      Shared0HashReferenceInput.Insts.Tls_codecSize.tls_serialized_len]
    [ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSize,
      ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSize.tls_serialized_len]
    [tls_codec.quic_vec.VLByteSlice.Insts.Tls_codecSerialize.Lawful,
      tls_codec.quic_vec.VLBytes.Insts.Tls_codecSerialize.Lawful]

/-- Serializing any `HashReferenceInput` returns. -/
theorem HashReferenceInput.ser_detached_ok (x : ciphersuite.hash_ref.HashReferenceInput) :
    ∃ r, tls_codec.Serialize.tls_serialize_detached.default
      ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSerialize x = ok r := by
  have h := ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSerialize.Lawful.tls_serialize_detached_spec x (by
    simp only [Serialize.tls_serialize_detached.pre, RustM.holds]; mvcgen)
  obtain ⟨r, hr, -⟩ := Aeneas.Std.triple_iff_exists_ok.1 h
  exact ⟨r, hr⟩

end openmls
