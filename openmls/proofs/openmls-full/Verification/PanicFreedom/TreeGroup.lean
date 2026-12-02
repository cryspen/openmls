/- `group/mod.rs` (`GroupId`, `GroupEpoch`). The `tls_serialized_len` of the tree index
types are in `PanicFreedom/CodecSizeProposals.lean`.

Out of scope (TLS codec impls, brief: callers get totality from the T7 hypotheses):
`LeafNodeIndex` / `GroupEpoch` / `GroupId` `tls_serialize`, `GroupId` (and `&GroupId`)
`tls_serialized_len` (`VLBytes`, proved panic free in the TlsCodec library:
`quic_vec.VLBytes.Insts.Tls_codecSize.tls_serialized_len_spec.panic_freedom`). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.TreeWF
import OpenmlsFull.Verification.PanicFreedom.DataClone
import OpenmlsFull.Verification.PanicFreedom.CodecCmp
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
set_option linter.unusedSimpArgs false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace openmls

@[spec] theorem group.GroupId.Insts.CoreCloneClone.clone.pf
  (self : group.GroupId) :
  ⦃ ⌜ True ⌝ ⦄
  group.GroupId.Insts.CoreCloneClone.clone self
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  exact triple_iff_exists_ok.mpr ⟨self, by simp [group.GroupId.Insts.CoreCloneClone.clone, vlbytes_clone_eq], trivial⟩

@[spec] theorem group.GroupId.Insts.CoreCmpPartialEqGroupId.eq.pf
  (self : group.GroupId)
  (other : group.GroupId) :
  ⦃ ⌜ True ⌝ ⦄
  group.GroupId.Insts.CoreCmpPartialEqGroupId.eq self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold group.GroupId.Insts.CoreCmpPartialEqGroupId.eq tls_codec.quic_vec.VLBytes.Insts.CoreCmpPartialEqVLBytes.eq
  hax_mvcgen

@[spec] theorem group.GroupId.Insts.CoreCmpOrd.cmp.pf
  (self : group.GroupId)
  (other : group.GroupId) :
  ⦃ ⌜ True ⌝ ⦄
  group.GroupId.Insts.CoreCmpOrd.cmp self other
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  -- `GroupId::cmp` is `VLBytes::cmp`, lexicographic by the axiom `Vec.u8_cmp_lex` (T10).
  unfold group.GroupId.Insts.CoreCmpOrd.cmp
  obtain ⟨r, hr, -⟩ := triple_iff_exists_ok.mp (VLBytes.cmp.spec_lex self.value other.value)
  exact triple_iff_exists_ok.mpr ⟨r, hr, trivial⟩

end openmls
