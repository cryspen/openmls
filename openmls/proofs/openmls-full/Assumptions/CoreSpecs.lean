/- Specs of std functions with an executable model (`MissingStdModels.lean`).

Hand-written; proved from the models, no axioms. -/
module

public import OpenmlsFull.Assumptions.Deps
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

namespace openmls

/-- `trailingOnesNat f n` (the model of `u32::trailing_ones`, `MissingStdModels.lean`) counts the
trailing one bits of `n`, looking at `f` bits at most. -/
theorem trailingOnesNat_spec : ∀ (f n : Nat), trailingOnesNat f n ≤ f ∧
    (∀ i < trailingOnesNat f n, n.testBit i) ∧
    (trailingOnesNat f n < f → n.testBit (trailingOnesNat f n) = false)
  | 0, n => by simp [trailingOnesNat]
  | f + 1, n => by
    obtain ⟨h1, h2, h3⟩ := trailingOnesNat_spec f (n / 2)
    by_cases hn : n % 2 = 1
    · simp only [trailingOnesNat, hn, ite_true]
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp [Nat.testBit_zero, hn]
        | succ j => rw [Nat.testBit_succ]; exact h2 j (by omega)
      · intro hlt; rw [Nat.testBit_succ]; exact h3 (by omega)
    · simp only [trailingOnesNat, hn, ite_false]
      refine ⟨by omega, by simp, fun _ => ?_⟩
      simp [Nat.testBit_zero]; omega

/-- `u32::trailing_ones` returns the number `r ≤ 32` of trailing one bits: bits `0 .. r-1` are set,
and bit `r` (if any) is not. Proved from the executable model. -/
theorem core.num.U32.trailing_ones.spec (x : Std.U32) :
    ∃ r, core.num.U32.trailing_ones x = ok r ∧ r.val ≤ 32 ∧
      (∀ i < r.val, x.val.testBit i) ∧ (r.val < 32 → x.val.testBit r.val = false) := by
  obtain ⟨h1, h2, h3⟩ := trailingOnesNat_spec 32 x.val
  have hv : (⟨trailingOnesNat 32 x.val⟩ : Std.U32).val = trailingOnesNat 32 x.val := by
    have : trailingOnesNat 32 x.val < 2 ^ 32 := by omega
    show (BitVec.ofNat 32 (trailingOnesNat 32 x.val)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt this
  exact ⟨_, rfl, by rw [hv]; exact h1, by rw [hv]; exact h2, by rw [hv]; exact h3⟩
end openmls
