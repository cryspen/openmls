/- `ciphersuite/hash_ref.rs` (T1 `CryptoHashTotal`; T7b, serializing the `HashReferenceInput`, is proved in `CodecHashRef.lean`). -/
import OpenmlsFull.Verification.PanicFreedom.ProposalsBase
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace openmls

@[spec] theorem ciphersuite.hash_ref.HashReference.Insts.CoreCloneClone.clone.pf
  (self : ciphersuite.hash_ref.HashReference) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.hash_ref.HashReference.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ciphersuite.hash_ref.HashReference.Insts.CoreCloneClone.clone
  hax_mvcgen

@[spec] theorem ciphersuite.hash_ref.HashReference.Insts.CoreCmpPartialEqHashReference.eq.pf
  (self : ciphersuite.hash_ref.HashReference)
  (other : ciphersuite.hash_ref.HashReference) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.hash_ref.HashReference.Insts.CoreCmpPartialEqHashReference.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ciphersuite.hash_ref.HashReference.Insts.CoreCmpPartialEqHashReference.eq
  hax_mvcgen

@[spec] theorem ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : ciphersuite.hash_ref.HashReferenceInput) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ciphersuite.hash_ref.HashReferenceInput.Insts.Tls_codecSize.tls_serialized_len
  hax_mvcgen

@[spec] theorem Shared0HashReferenceInput.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : ciphersuite.hash_ref.HashReferenceInput) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0HashReferenceInput.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0HashReferenceInput.Insts.Tls_codecSize.tls_serialized_len
  hax_mvcgen

@[spec] theorem ciphersuite.hash_ref.HashReference.new.pf
  {T0 : Type _} (openmls_traitscryptoOpenMlsCryptoInst :
  openmls_traits.crypto.OpenMlsCrypto T0) (value : Slice Std.U8)
  (ciphersuite1 : openmls_traits.types.Ciphersuite) (crypto : T0)
  (label : Slice Std.U8)
  (hhash : CryptoHashTotal openmls_traitscryptoOpenMlsCryptoInst crypto)
  (hl : label.val.length ≤ 2 ^ 14) (hv : value.val.length ≤ 2 ^ 31) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.hash_ref.HashReference.new openmls_traitscryptoOpenMlsCryptoInst value ciphersuite1 crypto label
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ciphersuite.hash_ref.HashReference.new
  pf_q
  all_goals (try (subst_vars; simp_all))

@[spec] theorem ciphersuite.hash_ref.make_proposal_ref.pf
  {T0 : Type _} (openmls_traitscryptoOpenMlsCryptoInst :
  openmls_traits.crypto.OpenMlsCrypto T0) (value : Slice Std.U8)
  (ciphersuite1 : openmls_traits.types.Ciphersuite) (crypto : T0)
  (hhash : CryptoHashTotal openmls_traitscryptoOpenMlsCryptoInst crypto)
  (hv : value.val.length ≤ 2 ^ 31) :
  ⦃ ⌜ True ⌝ ⦄
  ciphersuite.hash_ref.make_proposal_ref openmls_traitscryptoOpenMlsCryptoInst value ciphersuite1 crypto
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ciphersuite.hash_ref.make_proposal_ref
  pf_q
  all_goals (try (rename_i h; rw [h]; have hl := proposal_ref_label_len; omega))

end openmls
