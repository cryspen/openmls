/- Byte strings for the harness: hex decoding and conversions between Lean
lists and the aeneas `Slice` / `Vec` of `U8` (`Slice.from` is linear at
runtime: `@[csimp]` lemma in TlsCodec's MissingCoreModels, dep-patches/). -/
import Harness.Run
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

namespace Harness

def u8 (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

def slice {α : Type} (l : List α) : Except String (Slice α) :=
  if h : l.length ≤ Usize.max then .ok (Slice.from l h) else .error "slice too long"

def bytes (l : List Nat) : Except String (Slice Std.U8) := slice (l.map u8)

def vec {α : Type} (l : List α) : Except String (alloc.vec.Vec α) := slice l

def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then .ok (c.toNat - 'A'.toNat + 10)
  else .error s!"bad hex digit {c}"

/-- Hex string to bytes (as naturals). -/
def unhex (s : String) : Except String (List Nat) := do
  let rec go : List Char → Except String (List Nat)
    | [] => .ok []
    | a :: b :: rest => do
      let x ← hexDigit a; let y ← hexDigit b
      return (16 * x + y) :: (← go rest)
    | _ => .error "odd hex length"
  go s.toList

def toNats (s : Slice Std.U8) : List Nat := s.val.map (·.val)

end Harness
