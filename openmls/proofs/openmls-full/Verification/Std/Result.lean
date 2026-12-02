/- Spec library: `Result` methods and the `?` operator used by the proofs (CoreModels hax-lean v0.3.34).

TlsCodec's `MissingCoreModelsSpecs` already has `unwrap_or`, `is_err`, `Try::branch`,
`FromResidual::from_residual` (the two halves of `?`, tagged `@[spec]`), and `map`, `map_err`,
`is_ok_and` (generic in the closure, post-condition schematic, NOT tagged there). We tag `map` and
`map_err` here (`validate_commit` and its callees use `map_err` 8 times), and add `is_ok`.

`?` on a `Result`: `branch` gives `Continue v` / `Break (Err e)`; the `Break` arm calls
`from_residual`, whose spec has the hypothesis `⦃ From.from e ⦄`. `result_question_err` packages
the two for the common case where the error conversion is `From::Blanket` (identity). -/
import OpenmlsFull.Verification.Std.Iter
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.deprecated.syntax false
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000
namespace openmls

attribute [spec] core.result.Result.map_spec core.result.Result.map_err_spec

@[spec] theorem core.result.Result.is_ok_spec {T E : Type _} (x : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.is_ok x
    ⦃ ⇓ r => ⌜ r = match x with | .Ok _ => true | .Err _ => false ⌝ ⦄ := by
  unfold core.result.Result.is_ok; cases x <;> mvcgen

/-- `Result::is_ok` as an equation (for `simp`/`rw` in manual proofs). -/
theorem result_is_ok_eq {T E : Type _} (x : core.result.Result T E) :
    core.result.Result.is_ok x = ok (match x with | .Ok _ => true | .Err _ => false) := by
  unfold core.result.Result.is_ok; cases x <;> rfl

/-- `x?` on `Ok v`: `branch` continues with `v`. -/
theorem result_branch_ok {T E : Type _} (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch
      (core.result.Result.Ok v : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

/-- `x?` on `Err e`: `branch` breaks with the residual. -/
theorem result_branch_err {T E : Type _} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch
      (core.result.Result.Err e : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl

/-- The residual conversion of `?` with the identity `From` (same error type, `From::Blanket`). -/
theorem result_from_residual_blanket {T E : Type _} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual T
      (core.convert.From.Blanket (T := E)) (core.result.Result.Err e) =
      ok (core.result.Result.Err e) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual
  simp [core.convert.From.Blanket, core.convert.From.Blanket.from]

/-- `result_from_residual_blanket` under the name `?` elaborates to (`…NeverE`). -/
theorem result_from_residual_blanket' {T E : Type _} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual T
      (core.convert.From.Blanket (T := E)) (core.result.Result.Err e) =
      ok (core.result.Result.Err e) := result_from_residual_blanket e

end openmls
