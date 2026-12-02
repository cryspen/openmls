/- Specs of the clock / duration / atomic models of `Assumptions/{MissingStdModels,DepsModels}.lean`.

TRUST BASE T4: the wall clock. `SystemTime::now` is the `opaque` constant
`std.time.SystemTime.clock` (any value). No axiom: `validate_commit` only reaches `Lifetime::validate*`, which
handle the `Err` of `duration_since(UNIX_EPOCH)`. `Lifetime::new` (`expect` on it) would need
"the clock is not before the epoch" as an assumption. -/
import OpenmlsFull.Assumptions.DepsModels
import OpenmlsFull.Verification.HaxLemmas
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.unusedVariables false

namespace openmls

@[spec] theorem systemTime_now_spec :
    ⦃ ⌜ True ⌝ ⦄ std.time.SystemTime.now ⦃ ⇓ r => ⌜ r = std.time.SystemTime.clock ⌝ ⦄ :=
  triple_iff_exists_ok.2 ⟨_, rfl, rfl⟩

@[spec] theorem systemTime_unixEpoch_spec :
    ⦃ ⌜ True ⌝ ⦄ std.time.UNIX_EPOCH ⦃ ⇓ r => ⌜ r.nanos = 0 ⌝ ⦄ :=
  triple_iff_exists_ok.2 ⟨_, rfl, rfl⟩

/-- `duration_since` never panics; `Ok` of the difference iff `earlier <= self`, else `Err`. -/
@[spec] theorem systemTime_duration_since_spec (a b : std.time.SystemTime) :
    ⦃ ⌜ True ⌝ ⦄ std.time.SystemTime.duration_since a b
    ⦃ ⇓ r => ⌜ (b.nanos ≤ a.nanos ∧ ∃ d, r = core.result.Result.Ok d ∧ d.nanos = (a.nanos - b.nanos).toNat) ∨
        (a.nanos < b.nanos ∧ ∃ e, r = core.result.Result.Err e) ⌝ ⦄ := by
  apply triple_iff_exists_ok.2
  unfold std.time.SystemTime.duration_since
  by_cases h : b.nanos ≤ a.nanos
  · exact ⟨core.result.Result.Ok ⟨(a.nanos - b.nanos).toNat⟩, by simp [h],
      Or.inl ⟨h, ⟨(a.nanos - b.nanos).toNat⟩, rfl, rfl⟩⟩
  · exact ⟨core.result.Result.Err ⟨⟨(b.nanos - a.nanos).toNat⟩⟩, by simp [h],
      Or.inr ⟨by omega, ⟨⟨(b.nanos - a.nanos).toNat⟩⟩, rfl⟩⟩

theorem systemTime_duration_since_self (a : std.time.SystemTime) :
    std.time.SystemTime.duration_since a a = ok (core.result.Result.Ok ⟨0⟩) := by
  simp [std.time.SystemTime.duration_since]

/-- `Duration::as_secs` never panics; its value is the number of whole seconds. -/
@[spec] theorem duration_as_secs_spec (d : core.time.Duration) :
    ⦃ ⌜ True ⌝ ⦄ core.time.Duration.as_secs d
    ⦃ ⇓ r => ⌜ r.val = (d.nanos / 1000000000) % 2 ^ 64 ⌝ ⦄ := by
  apply triple_iff_exists_ok.2
  exact ⟨_, rfl, by simp [Std.UScalar.val, BitVec.toNat_ofNat]⟩

/-- No truncation for a duration below `2^64` seconds (all of std's). -/
theorem duration_as_secs_val (d : core.time.Duration) (h : d.nanos / 1000000000 < 2 ^ 64) :
    ∃ r, core.time.Duration.as_secs d = ok r ∧ r.val = d.nanos / 1000000000 :=
  ⟨_, rfl, by simp only [Std.UScalar.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h⟩

@[spec] theorem duration_lt_spec (a b : core.time.Duration) :
    ⦃ ⌜ True ⌝ ⦄ core.time.Duration.Insts.CoreCmpPartialOrdDuration.lt a b
    ⦃ ⇓ r => ⌜ r = decide (a.nanos < b.nanos) ⌝ ⦄ :=
  triple_iff_exists_ok.2 ⟨_, rfl, rfl⟩

@[spec] theorem systemTime_lt_spec (a b : std.time.SystemTime) :
    ⦃ ⌜ True ⌝ ⦄ std.time.SystemTime.Insts.CoreCmpPartialOrdSystemTime.lt a b
    ⦃ ⇓ r => ⌜ r = decide (a.nanos < b.nanos) ⌝ ⦄ :=
  triple_iff_exists_ok.2 ⟨_, rfl, rfl⟩

/-! ## `AtomicBool` -/

@[spec] theorem atomicBool_new_spec (b : Bool) :
    ⦃ ⌜ True ⌝ ⦄ core.sync.atomic.AtomicBoolAlign1U8.new b ⦃ ⇓ a => ⌜ a.val = b ⌝ ⦄ :=
  triple_iff_exists_ok.2 ⟨_, rfl, rfl⟩

@[spec] theorem atomicBool_load_spec
    (a : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8))
    (o : core.sync.atomic.Ordering) :
    ⦃ ⌜ True ⌝ ⦄ core.sync.atomic.AtomicBoolAlign1U8.load a o ⦃ ⇓ r => ⌜ r = a.val ⌝ ⦄ :=
  triple_iff_exists_ok.2 ⟨_, rfl, rfl⟩

/-- `load` after `new` returns the stored value. -/
theorem atomicBool_load_new (b : Bool) (o : core.sync.atomic.Ordering) :
    (do let a ← core.sync.atomic.AtomicBoolAlign1U8.new b
        core.sync.atomic.AtomicBoolAlign1U8.load a o) = ok b := by
  simp [core.sync.atomic.AtomicBoolAlign1U8.new, core.sync.atomic.AtomicBoolAlign1U8.load]

end openmls
