/- Running extracted code: turn `RustM` results into `Except` and small helpers
shared by the test-vector runners. -/
import OpenmlsFull.Extraction.Funs
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

namespace Harness

/-- The value of a terminated computation, or why it has none (`div` cannot be
observed: a diverging computation does not return). -/
def run {α : Type} (x : RustM α) : Except String α :=
  match RustM.match x with
  | .ok a => .ok a
  | .div => .error "diverged"
  | .vis (.fail e) _ => .error s!"failed: {repr e}"

/-- `run`, in `IO`, with a label for the error message. -/
def runIO {α : Type} (what : String) (x : RustM α) : IO α :=
  match run x with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def u32 (n : Nat) : Std.U32 := ⟨n⟩

/-- Outcome of one test vector. -/
structure Outcome where
  label : String
  passed : Nat := 0
  failed : Array String := #[]
  skipped : Array String := #[]

def Outcome.check (o : Outcome) (ok : Bool) (msg : String) : Outcome :=
  if ok then { o with passed := o.passed + 1 } else { o with failed := o.failed.push msg }

def Outcome.report (o : Outcome) : IO Bool := do
  IO.println s!"{o.label}: {o.passed} checks passed, {o.failed.size} failed, {o.skipped.size} skipped"
  for m in o.skipped.toList do IO.println s!"  SKIP {m}"
  for m in o.failed.toList.take 20 do IO.println s!"  FAIL {m}"
  pure o.failed.isEmpty

end Harness
