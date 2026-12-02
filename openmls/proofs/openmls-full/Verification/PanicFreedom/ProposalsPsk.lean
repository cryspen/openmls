/- panic freedom of `schedule/psk.rs` (comparisons, clones, sizes; `tls_serialize` codec impls are out of scope, T7). -/
import OpenmlsFull.Verification.PanicFreedom.ProposalsBase
import OpenmlsFull.Verification.PanicFreedom.DataSimple
import OpenmlsFull.Verification.PanicFreedom.TreeBasic
import OpenmlsFull.Verification.PanicFreedom.TreeGroup
import OpenmlsFull.Verification.PanicFreedom.CodecCmp
import OpenmlsFull.Verification.PanicFreedom.CodecSizeProposals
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

@[spec] theorem schedule.psk.ResumptionPskUsage.Insts.CoreCmpPartialEqResumptionPskUsage.eq.pf
  (self : schedule.psk.ResumptionPskUsage)
  (other : schedule.psk.ResumptionPskUsage) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ResumptionPskUsage.Insts.CoreCmpPartialEqResumptionPskUsage.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ResumptionPskUsage.Insts.CoreCmpPartialEqResumptionPskUsage.eq
  pf_q

@[spec] theorem schedule.psk.ResumptionPsk.Insts.CoreCmpPartialEqResumptionPsk.eq.pf
  (self : schedule.psk.ResumptionPsk)
  (other : schedule.psk.ResumptionPsk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ResumptionPsk.Insts.CoreCmpPartialEqResumptionPsk.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ResumptionPsk.Insts.CoreCmpPartialEqResumptionPsk.eq
  pf_q

@[spec] theorem schedule.psk.ExternalPsk.Insts.CoreCmpPartialEqExternalPsk.eq.pf
  (self : schedule.psk.ExternalPsk)
  (other : schedule.psk.ExternalPsk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ExternalPsk.Insts.CoreCmpPartialEqExternalPsk.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ExternalPsk.Insts.CoreCmpPartialEqExternalPsk.eq
  pf_q

@[spec] theorem schedule.psk.Psk.Insts.CoreCmpPartialEqPsk.eq.pf
  (self : schedule.psk.Psk)
  (other : schedule.psk.Psk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.Psk.Insts.CoreCmpPartialEqPsk.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.Psk.Insts.CoreCmpPartialEqPsk.eq
  pf_q
  all_goals (exfalso; subst_vars; simp_all (config := {zetaDelta := true}) [schedule.psk.Psk.read_discriminant])

@[spec] theorem schedule.psk.PreSharedKeyId.Insts.CoreCmpPartialEqPreSharedKeyId.eq.pf
  (self : schedule.psk.PreSharedKeyId)
  (other : schedule.psk.PreSharedKeyId) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.PreSharedKeyId.Insts.CoreCmpPartialEqPreSharedKeyId.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.PreSharedKeyId.Insts.CoreCmpPartialEqPreSharedKeyId.eq
  pf_q

@[spec] theorem schedule.psk.ResumptionPsk.Insts.CoreCloneClone.clone.pf
  (self : schedule.psk.ResumptionPsk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ResumptionPsk.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ResumptionPsk.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem schedule.psk.ExternalPsk.Insts.CoreCloneClone.clone.pf
  (self : schedule.psk.ExternalPsk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ExternalPsk.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ExternalPsk.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem schedule.psk.Psk.Insts.CoreCloneClone.clone.pf
  (self : schedule.psk.Psk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.Psk.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.Psk.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem schedule.psk.PreSharedKeyId.Insts.CoreCloneClone.clone.pf
  (self : schedule.psk.PreSharedKeyId) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.PreSharedKeyId.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.PreSharedKeyId.Insts.CoreCloneClone.clone
  pf_q

@[spec] theorem schedule.psk.PreSharedKeyId.impl.psk_nonce.pf
  (self : schedule.psk.PreSharedKeyId) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.PreSharedKeyId.impl.psk_nonce self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.PreSharedKeyId.impl.psk_nonce
  pf_q

@[spec] theorem schedule.psk.PreSharedKeyId.validate_nonce.pf
  (self : schedule.psk.PreSharedKeyId)
  (ciphersuite1 : openmls_traits.types.Ciphersuite) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.PreSharedKeyId.validate_nonce self ciphersuite1
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.PreSharedKeyId.validate_nonce
  pf_q

@[spec] theorem schedule.psk.ResumptionPskUsage.Insts.CoreCmpOrd.cmp.pf
  (self : schedule.psk.ResumptionPskUsage)
  (other : schedule.psk.ResumptionPskUsage) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ResumptionPskUsage.Insts.CoreCmpOrd.cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ResumptionPskUsage.Insts.CoreCmpOrd.cmp
  pf_q

@[spec] theorem schedule.psk.ResumptionPsk.Insts.CoreCmpOrd.cmp.pf
  (self : schedule.psk.ResumptionPsk)
  (other : schedule.psk.ResumptionPsk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ResumptionPsk.Insts.CoreCmpOrd.cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ResumptionPsk.Insts.CoreCmpOrd.cmp
  pf_q

@[spec] theorem schedule.psk.ExternalPsk.Insts.CoreCmpOrd.cmp.pf
  (self : schedule.psk.ExternalPsk)
  (other : schedule.psk.ExternalPsk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.ExternalPsk.Insts.CoreCmpOrd.cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.ExternalPsk.Insts.CoreCmpOrd.cmp
  pf_q

@[spec] theorem schedule.psk.Psk.Insts.CoreCmpOrd.cmp.pf
  (self : schedule.psk.Psk)
  (other : schedule.psk.Psk) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.Psk.Insts.CoreCmpOrd.cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.Psk.Insts.CoreCmpOrd.cmp
  pf_q

@[spec] theorem schedule.psk.PreSharedKeyId.Insts.CoreCmpOrd.cmp.pf
  (self : schedule.psk.PreSharedKeyId)
  (other : schedule.psk.PreSharedKeyId) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.PreSharedKeyId.Insts.CoreCmpOrd.cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.PreSharedKeyId.Insts.CoreCmpOrd.cmp
  pf_q

@[spec] theorem schedule.psk.PreSharedKeyId.Insts.CoreCmpPartialOrdPreSharedKeyId.partial_cmp.pf
  (self : schedule.psk.PreSharedKeyId)
  (other : schedule.psk.PreSharedKeyId) :
  ⦃ ⌜ True ⌝ ⦄
  schedule.psk.PreSharedKeyId.Insts.CoreCmpPartialOrdPreSharedKeyId.partial_cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold schedule.psk.PreSharedKeyId.Insts.CoreCmpPartialOrdPreSharedKeyId.partial_cmp
  pf_q

end openmls
