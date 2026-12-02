/- Specs of dependency items that `validate_commit` calls directly: the executable models of `Assumptions/`
(`log` with logging off (T2), `Box::as_ref`, `HashSet::new`, `openmls_traits::types::Ciphersuite`
helpers) and a few extracted functions of the dependencies (`openmls_traits` of TraitsCodec,
`tls_codec::VLBytes`, `<[T]>::contains`, `format!` arguments). Nothing here is assumed. -/
import Hax
import OpenmlsFull.Assumptions.DepsModels
import OpenmlsFull.Verification.Std.Collections
import OpenmlsFull.Verification.Std.Vec
import OpenmlsFull.Verification.Std.Triple
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000
namespace openmls

/-! ## core / alloc -/

/-- `<[T]>::contains`: total when the instance's `eq` is. -/
@[spec] theorem core.slice.Slice.contains_spec {T : Type _} (inst : core.cmp.PartialEq T T)
    (s : Slice T) (v : T) :
    ⦃ ⌜ ∀ a b, ∃ r, inst.eq a b = ok r ⌝ ⦄ core.slice.Slice.contains inst s v
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply RustM.triple_of_pre
  intro h
  unfold core.slice.Slice.contains rust_primitives.slice.slice_contains
  generalize s.val = l
  induction l with
  | nil =>
    simp only [rust_primitives.slice.slice_contains_go]
    exact triple_of_ok_exists ⟨_, rfl, trivial⟩
  | cons y ys ih =>
    obtain ⟨r, hr⟩ := h y v
    unfold rust_primitives.slice.slice_contains_go
    simp only [hr, bind_ok]
    split
    · exact triple_of_ok_exists ⟨_, rfl, trivial⟩
    · exact ih

/-- `format!("..{}", s)` of a `&str`: the display argument never panics. -/
@[spec] theorem core.fmt.rt.Argument.new_display_str_spec (s : Str) :
    ⦃ ⌜ True ⌝ ⦄ core.fmt.rt.Argument.new_display
      (core.Shared0T.Insts.CoreFmtDisplay core.Str.Insts.CoreFmtDisplay) s
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply core.fmt.rt.Argument.new_display_spec
  simp [core.Shared0T.Insts.CoreFmtDisplay, core.Str.Insts.CoreFmtDisplay]
  mvcgen

-- `Box::as_ref` is the identity (`Assumptions/FunsExternal.lean`).
attribute [spec] alloc.Box.Insts.CoreConvertAsRef.as_ref_spec

@[spec] theorem hashSet_new_spec (T : Type) :
    ⦃ ⌜ True ⌝ ⦄ std.collections.hash.set.HashSetTRandomStateGlobal.new T ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold std.collections.hash.set.HashSetTRandomStateGlobal.new; hax_mvcgen

theorem vecU8_eq_total : EqTotal (alloc.vec.Vec.Insts.CoreCmpEq core.U8.Insts.CoreCmpEq) := by
  intro a b
  obtain ⟨r, h, -⟩ := Aeneas.Std.triple_iff_exists_ok.1
    (alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq_u8_spec a b)
  exact ⟨r, h⟩

/-! ## `log` (T2: logging is off) -/

@[spec] theorem log.STATIC_MAX_LEVEL_spec :
    ⦃ ⌜ True ⌝ ⦄ log.STATIC_MAX_LEVEL ⦃ ⇓ r => ⌜ r = log.LevelFilter.Off ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

@[spec] theorem log.max_level_spec :
    ⦃ ⌜ True ⌝ ⦄ log.max_level ⦃ ⇓ r => ⌜ r = log.LevelFilter.Off ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

/-- `level <= filter` for the `log` instance: compares the numeric values. -/
@[spec high] theorem log.Level.le_spec (l : log.Level) (f : log.LevelFilter) :
    ⦃ ⌜ True ⌝ ⦄ core.cmp.PartialOrd.le.default log.Level.Insts.CoreCmpPartialOrdLevelFilter l f
    ⦃ ⇓ r => ⌜ r = decide (l.rank ≤ f.rank) ⌝ ⦄ := by
  apply triple_of_ok_exists
  refine ⟨decide (l.rank ≤ f.rank), ?_, rfl⟩
  unfold core.cmp.PartialOrd.le.default
  simp only [log.Level.Insts.CoreCmpPartialOrdLevelFilter, log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp, bind_ok]
  by_cases h1 : l.rank < f.rank
  · simp [h1, Nat.le_of_lt h1]
  · by_cases h2 : l.rank = f.rank <;> simp [h1, h2] <;> omega

/-! ## `tls_codec::VLBytes` -/

@[spec] theorem tls_codec.quic_vec.VLBytes.new_spec (v : alloc.vec.Vec Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ tls_codec.quic_vec.VLBytes.new v ⦃ ⇓ r => ⌜ r = { vec := v } ⌝ ⦄ := by
  unfold tls_codec.quic_vec.VLBytes.new; hax_mvcgen

@[spec] theorem tls_codec.quic_vec.VLBytes.as_slice_spec (self : tls_codec.quic_vec.VLBytes) :
    ⦃ ⌜ True ⌝ ⦄ tls_codec.quic_vec.VLBytes.as_slice self
    ⦃ ⇓ r => ⌜ r.val = (self.vec : Slice Std.U8).val ⌝ ⦄ := by
  unfold tls_codec.quic_vec.VLBytes.as_slice tls_codec.quic_vec.VLBytes.impl.vec
  simp [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    core.Slice.Insts.CoreConvertAsRefSlice.as_ref, rust_primitives.sequence.seq_to_slice]
  exact triple_of_ok_exists ⟨_, rfl, rfl⟩

/-! ## `openmls_traits` (TraitsCodec extraction; `Ciphersuite` models of `DepsModels.lean`) -/

@[spec] theorem openmls_traits.types.Ciphersuite.hash_algorithm_spec (cs : openmls_traits.types.Ciphersuite) :
    ⦃ ⌜ True ⌝ ⦄ openmls_traits.types.Ciphersuite.hash_algorithm cs ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  cases cs <;> (unfold openmls_traits.types.Ciphersuite.hash_algorithm; hax_mvcgen)

@[spec] theorem openmls_traits.types.Ciphersuite.hash_length_spec (cs : openmls_traits.types.Ciphersuite) :
    ⦃ ⌜ True ⌝ ⦄ openmls_traits.types.Ciphersuite.hash_length cs ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold openmls_traits.types.Ciphersuite.hash_length; hax_mvcgen

theorem is_grease_value_ok (v : Std.U16) :
    ∃ b, openmls_traits.grease.is_grease_value v = ok b := by
  unfold openmls_traits.grease.is_grease_value
  split <;> exact ⟨_, rfl⟩

@[spec] theorem openmls_traits.grease.is_grease_value_spec (v : Std.U16) :
    ⦃ ⌜ True ⌝ ⦄ openmls_traits.grease.is_grease_value v ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨b, hb⟩ := is_grease_value_ok v
  exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, hb, trivial⟩

@[spec] theorem openmls_traits.types.Ciphersuite.size_spec (cs : openmls_traits.types.Ciphersuite) :
    ⦃ ⌜ True ⌝ ⦄ openmls_traits.types.Ciphersuite.Insts.Tls_codecSize.tls_serialized_len cs
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold openmls_traits.types.Ciphersuite.Insts.Tls_codecSize.tls_serialized_len
  hax_mvcgen

@[spec] theorem openmls_traits.types.Ciphersuite.clone_spec (cs : openmls_traits.types.Ciphersuite) :
    ⦃ ⌜ True ⌝ ⦄ openmls_traits.types.Ciphersuite.Insts.CoreCloneClone.clone cs
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold openmls_traits.types.Ciphersuite.Insts.CoreCloneClone.clone
  hax_mvcgen

@[spec] theorem openmls_traits.types.Ciphersuite.eq_spec (a b : openmls_traits.types.Ciphersuite) :
    ⦃ ⌜ True ⌝ ⦄ openmls_traits.types.Ciphersuite.Insts.CoreCmpPartialEqCiphersuite.eq a b
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold openmls_traits.types.Ciphersuite.Insts.CoreCmpPartialEqCiphersuite.eq
  hax_mvcgen

@[spec] theorem openmls_traits.types.VerifiableCiphersuite.from_spec (cs : openmls_traits.types.Ciphersuite) :
    ⦃ ⌜ True ⌝ ⦄ openmls_traits.types.VerifiableCiphersuite.Insts.CoreConvertFromCiphersuite.from cs
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold openmls_traits.types.VerifiableCiphersuite.Insts.CoreConvertFromCiphersuite.from
  hax_mvcgen

end openmls
