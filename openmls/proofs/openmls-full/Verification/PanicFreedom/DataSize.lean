/- TLS codec: tls_serialized_len (the cheap ones). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
set_option linter.deprecated.syntax false
set_option linter.ambiguousOpen false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace openmls

@[spec] theorem Shared0LastResortExtension.Insts.Tls_codecSize.tls_serialized_len.pf
  (self : extensions.last_resort.LastResortExtension) :
  ⦃ ⌜ True ⌝ ⦄
  Shared0LastResortExtension.Insts.Tls_codecSize.tls_serialized_len self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold Shared0LastResortExtension.Insts.Tls_codecSize.tls_serialized_len; hax_mvcgen

