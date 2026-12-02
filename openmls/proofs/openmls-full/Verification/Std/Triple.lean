/- Generic facts about total-correctness triples `⦃ ⌜ P ⌝ ⦄ m ⦃ ⇓ r => ⌜ Q r ⌝ ⦄` of `RustM` and
about aeneas `loop`s, used by every panic-freedom proof:
- `triple_of_ok_exists`, `ok_of_pf`, `pf_of_ex_ok`, `pf_true_of_triple`, `triple_pre_elim`: moving
  between triples and `∃ r, m = ok r` equations, and discharging a pure precondition;
- `loop_pf` (a natural measure indexed invariant), `loop_pf_of_dec` / `loop_pf_of_dec'` (a measure
  on the state): a `loop` returns when each iteration returns and decreases the measure.
Nothing here is assumed. -/
import Aeneas
import CoreModels
import OpenmlsFull.Verification.HaxLemmas
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.unusedVariables false
universe u v
namespace openmls

/-- A triple from an `∃ r, m = ok r ∧ Q r` fact. -/
theorem triple_of_ok_exists {α : Type _} {m : RustM α} {Q : α → Prop}
    (h : ∃ a, m = ok a ∧ Q a) : ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ r => ⌜ Q r ⌝ ⦄ :=
  triple_iff_exists_ok.2 h

/-- A panic-freedom triple gives an `ok` equation. -/
theorem ok_of_pf {α : Type _} {m : RustM α} (h : ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ _ => ⌜ True ⌝ ⦄) :
    ∃ r, m = ok r := by
  obtain ⟨a, ha, -⟩ := Aeneas.Std.triple_iff_exists_ok.1 h
  exact ⟨a, ha⟩

/-- Panic freedom from an `ok` equation. -/
theorem pf_of_ex_ok {α : Type _} {x : RustM α} (h : ∃ r, x = ok r) :
    ⦃ ⌜ True ⌝ ⦄ x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := h
  exact triple_iff_exists_ok.2 ⟨r, hr, trivial⟩

/-- Forget the postcondition of a triple. -/
theorem pf_true_of_triple {α : Type _} {m : RustM α} {P : α → Prop}
    (h : ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ r => ⌜ P r ⌝ ⦄) : ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr, -⟩ := triple_iff_exists_ok.mp h
  exact triple_iff_exists_ok.mpr ⟨r, hr, trivial⟩

/-- Discharge the pure precondition of a (contract-shaped) triple. -/
theorem triple_pre_elim {α : Type _} {P : Prop} {m : RustM α} {Q}
    (h : ⦃ ⌜ P ⌝ ⦄ m ⦃ Q ⦄) (hp : P) : ⦃ ⌜ True ⌝ ⦄ m ⦃ Q ⦄ :=
  (SPred.pure_intro hp).trans h

/-! ## Loops -/

/-- A loop returns if each iteration returns and, when it continues, the new state satisfies the
invariant at a smaller index. -/
theorem loop_pf {α : Type u} {β : Type v} (body : α → RustM (ControlFlow α β)) (Inv : Nat → α → Prop)
    (h : ∀ n a, Inv n a →
      ⦃ ⌜ True ⌝ ⦄ body a ⦃ ⇓ r => ⌜ match r with
        | cont a' => ∃ n', n' < n ∧ Inv n' a'
        | done _ => True ⌝ ⦄) :
    ∀ n a, Inv n a → ⦃ ⌜ True ⌝ ⦄ loop body a ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha
    obtain ⟨r, hr, hp⟩ := Aeneas.Std.triple_iff_exists_ok.1 (h n a ha)
    rw [loop.eq_1, hr]
    cases r with
    | done b => exact Aeneas.Std.triple_iff_exists_ok.2 ⟨b, by simp, trivial⟩
    | cont a' =>
      obtain ⟨n', hn', ha'⟩ := hp
      simpa using ih n' hn' a' ha'

/-- A loop returns if the body returns, preserves an invariant and decreases a measure on
`cont`. -/
theorem loop_pf_of_dec {α β : Type u} {body : α → RustM (ControlFlow α β)} (init : α)
    (μ : α → Nat) (inv : α → Prop) (hinit : inv init)
    (h : ∀ x, inv x → ⦃ ⌜ True ⌝ ⦄ body x
      ⦃ ⇓ cf => ⌜ match cf with | .cont r => μ r < μ x ∧ inv r | .done _ => True ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ loop body init ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply loop_spec (inv := inv) (rel := (· < ·)) (termination := μ) wellFounded_lt hinit
  intro x hx
  obtain ⟨r, hr, hp⟩ := Aeneas.Std.triple_iff_exists_ok.1 (h x hx)
  rw [hr]
  cases r with
  | cont r => exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, rfl, ⟨hp.2, Or.inl hp.1⟩⟩
  | done r => exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, rfl, trivial⟩

/-- `loop_pf_of_dec` without invariant. -/
theorem loop_pf_of_dec' {α β : Type u} {body : α → RustM (ControlFlow α β)} (init : α)
    (μ : α → Nat)
    (h : ∀ x, ⦃ ⌜ True ⌝ ⦄ body x
      ⦃ ⇓ cf => ⌜ match cf with | .cont r => μ r < μ x | .done _ => True ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ loop body init ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply loop_pf_of_dec init μ (fun _ => True) trivial
  intro x _
  obtain ⟨r, hr, hp⟩ := Aeneas.Std.triple_iff_exists_ok.1 (h x)
  rw [hr]
  cases r with
  | cont r => exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, rfl, ⟨hp, trivial⟩⟩
  | done r => exact Aeneas.Std.triple_iff_exists_ok.2 ⟨_, rfl, trivial⟩

end openmls
