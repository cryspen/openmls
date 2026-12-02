/- Codec: `Ord::cmp` of `VLBytes` / `GroupId`, from the axiom `Vec.u8_cmp_lex` (TrustBase T10). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Assumptions.TrustBase
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.deprecated.syntax false
set_option linter.unusedVariables false
namespace openmls

/-- `VLBytes::cmp` is the lexicographic comparison of the byte lists. -/
@[spec] theorem VLBytes.cmp.spec_lex (self other : tls_codec.quic_vec.VLBytes) :
    ⦃ ⌜ True ⌝ ⦄ tls_codec.quic_vec.VLBytes.Insts.CoreCmpOrd.cmp self other
    ⦃ ⇓ r => ⌜ r = lexCmpU8 (self.vec : Slice Std.U8).val (other.vec : Slice Std.U8).val ⌝ ⦄ := by
  unfold tls_codec.quic_vec.VLBytes.Insts.CoreCmpOrd.cmp
  rw [Vec.u8_cmp_lex]
  exact triple_iff_exists_ok.mpr ⟨_, rfl, rfl⟩

end openmls
