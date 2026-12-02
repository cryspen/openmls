/- Spec library: comparison items used by the proofs (CoreModels hax-lean v0.3.34).

`PartialEq::ne` / `PartialOrd::{le,lt,gt,ge}` default methods (hypothesis on the underlying
`eq` / `partial_cmp` call, post-condition schematic: the pattern of TlsCodec's generic specs),
the unsigned scalar instances (`partial_cmp`, `cmp` are `compare` on the values) and
`Iterator::min` on a `Yields` iterator with a pure comparison. -/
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

@[spec] theorem core.cmp.PartialEq.ne.default_spec {S R : Type _}
    (inst : core.cmp.PartialEq S R) (a : S) (b : R) {Q : PostCond Bool RustM.postShape}
    (h : ⦃ ⌜ True ⌝ ⦄ inst.eq a b ⦃ ⇓ r => ⌜ Aeneas.Std.PostCond.ok Q (decide (r = false)) ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ core.cmp.PartialEq.ne.default inst a b ⦃ Q ⦄ := by
  unfold core.cmp.PartialEq.ne.default
  mvcgen [h]

/-- With a pure `eq`: `ne` is its negation. -/
theorem cmp_ne_default_eq {S R : Type _} (inst : core.cmp.PartialEq S R) (a : S) (b : R) (r : Bool)
    (h : inst.eq a b = ok r) :
    core.cmp.PartialEq.ne.default inst a b = ok (decide (r = false)) := by
  simp [core.cmp.PartialEq.ne.default, h]

@[spec] theorem core.cmp.PartialOrd.le.default_spec {S R : Type _}
    (inst : core.cmp.PartialOrd S R) (a : S) (b : R) {Q : PostCond Bool RustM.postShape}
    (h : ⦃ ⌜ True ⌝ ⦄ inst.partial_cmp a b ⦃ ⇓ o => ⌜ Aeneas.Std.PostCond.ok Q
      (match o with
       | some .Less => true | some .Equal => true | some .Greater => false | none => false) ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ core.cmp.PartialOrd.le.default inst a b ⦃ Q ⦄ := by
  unfold core.cmp.PartialOrd.le.default
  mvcgen [h]

@[spec] theorem core.cmp.PartialOrd.lt.default_spec {S R : Type _}
    (inst : core.cmp.PartialOrd S R) (a : S) (b : R) {Q : PostCond Bool RustM.postShape}
    (h : ⦃ ⌜ True ⌝ ⦄ inst.partial_cmp a b ⦃ ⇓ o => ⌜ Aeneas.Std.PostCond.ok Q
      (match o with
       | some .Less => true | some .Equal => false | some .Greater => false | none => false) ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ core.cmp.PartialOrd.lt.default inst a b ⦃ Q ⦄ := by
  unfold core.cmp.PartialOrd.lt.default
  mvcgen [h]

@[spec] theorem core.cmp.PartialOrd.gt.default_spec {S R : Type _}
    (inst : core.cmp.PartialOrd S R) (a : S) (b : R) {Q : PostCond Bool RustM.postShape}
    (h : ⦃ ⌜ True ⌝ ⦄ inst.partial_cmp a b ⦃ ⇓ o => ⌜ Aeneas.Std.PostCond.ok Q
      (match o with
       | some .Less => false | some .Equal => false | some .Greater => true | none => false) ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ core.cmp.PartialOrd.gt.default inst a b ⦃ Q ⦄ := by
  unfold core.cmp.PartialOrd.gt.default
  mvcgen [h]

@[spec] theorem core.cmp.PartialOrd.ge.default_spec {S R : Type _}
    (inst : core.cmp.PartialOrd S R) (a : S) (b : R) {Q : PostCond Bool RustM.postShape}
    (h : ⦃ ⌜ True ⌝ ⦄ inst.partial_cmp a b ⦃ ⇓ o => ⌜ Aeneas.Std.PostCond.ok Q
      (match o with
       | some .Less => false | some .Equal => true | some .Greater => true | none => false) ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ core.cmp.PartialOrd.ge.default inst a b ⦃ Q ⦄ := by
  unfold core.cmp.PartialOrd.ge.default
  mvcgen [h]

/-! ### Unsigned scalars -/

/-- `cmp` of two unsigned scalars of the same type: `compare` on the values. -/
def ordOfNat (a b : Nat) : core.cmp.Ordering :=
  match compare a b with
  | .lt => .Less
  | .eq => .Equal
  | .gt => .Greater

theorem u8_cmp_eq (a b : Std.U8) :
    core.U8.Insts.CoreCmpOrd.cmp a b = ok (ordOfNat a.val b.val) := rfl
theorem u16_cmp_eq (a b : Std.U16) :
    core.U16.Insts.CoreCmpOrd.cmp a b = ok (ordOfNat a.val b.val) := rfl
theorem u32_cmp_eq (a b : Std.U32) :
    core.U32.Insts.CoreCmpOrd.cmp a b = ok (ordOfNat a.val b.val) := rfl
theorem u64_cmp_eq (a b : Std.U64) :
    core.U64.Insts.CoreCmpOrd.cmp a b = ok (ordOfNat a.val b.val) := rfl

@[spec] theorem core.U8.Insts.CoreCmpOrd.cmp_spec (a b : Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ core.U8.Insts.CoreCmpOrd.cmp a b ⦃ ⇓ r => ⌜ r = ordOfNat a.val b.val ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.2 ⟨_, u8_cmp_eq a b, rfl⟩
@[spec] theorem core.U16.Insts.CoreCmpOrd.cmp_spec (a b : Std.U16) :
    ⦃ ⌜ True ⌝ ⦄ core.U16.Insts.CoreCmpOrd.cmp a b ⦃ ⇓ r => ⌜ r = ordOfNat a.val b.val ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.2 ⟨_, u16_cmp_eq a b, rfl⟩
@[spec] theorem core.U32.Insts.CoreCmpOrd.cmp_spec (a b : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄ core.U32.Insts.CoreCmpOrd.cmp a b ⦃ ⇓ r => ⌜ r = ordOfNat a.val b.val ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.2 ⟨_, u32_cmp_eq a b, rfl⟩
@[spec] theorem core.U64.Insts.CoreCmpOrd.cmp_spec (a b : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.U64.Insts.CoreCmpOrd.cmp a b ⦃ ⇓ r => ⌜ r = ordOfNat a.val b.val ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.2 ⟨_, u64_cmp_eq a b, rfl⟩

/-- `partial_cmp` of unsigned scalars is `Some (compare ..)`. -/
theorem uscalar_partial_cmp_eq {ty : UScalarTy} (a b : UScalar ty) :
    (core.mkUPartialOrd (ty := ty)).partial_cmp a b = ok (some (ordOfNat a.val b.val)) := rfl
/-! ### `==` and `clone` on unsigned scalars -/

@[spec] theorem core.U16.Insts.CoreCmpPartialEqU16.eq_val_spec (x y : Std.U16) :
    ⦃ ⌜ True ⌝ ⦄ core.U16.Insts.CoreCmpPartialEqU16.eq x y ⦃ ⇓ r => ⌜ r = decide (x = y) ⌝ ⦄ := by
  simp only [core.U16.Insts.CoreCmpPartialEqU16]; mvcgen; by_cases h : x = y <;> simp [h]

@[spec] theorem core.U32.Insts.CoreCmpPartialEqU32.eq_val_spec (x y : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄ core.U32.Insts.CoreCmpPartialEqU32.eq x y ⦃ ⇓ r => ⌜ r = decide (x = y) ⌝ ⦄ := by
  simp only [core.U32.Insts.CoreCmpPartialEqU32]; mvcgen; by_cases h : x = y <;> simp [h]

@[spec] theorem core.U16.Insts.CoreCloneClone.clone_val_spec (x : Std.U16) :
    ⦃ ⌜ True ⌝ ⦄ core.U16.Insts.CoreCloneClone.clone x ⦃ ⇓ r => ⌜ r = x ⌝ ⦄ := by
  unfold core.U16.Insts.CoreCloneClone.clone; mvcgen

/-! ### `Iterator::min` -/

/-- Minimum of a list by a comparison (first minimum wins, as in std). -/
def minByL {α : Type _} (c : α → α → core.cmp.Ordering) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun m y => match c y m with | .Less => y | _ => m) x)

theorem iter_min_loop_yields {I Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (ord : core.cmp.Ord Item) (c : Item → Item → core.cmp.Ordering)
    (hc : ∀ x y, ord.cmp x y = ok (c x y)) :
    ∀ (l : List Item) (it : I) (m : Item), Yields iI it l →
      core.iter.traits.iterator.iter_min_loop iI ord it m =
        ok (l.foldl (fun m y => match c y m with | .Less => y | _ => m) m) := by
  intro l
  induction l with
  | nil =>
    intro it m ⟨it', h⟩
    unfold core.iter.traits.iterator.iter_min_loop
    rw [loop.eq_1]
    simp [core.iter.traits.iterator.iter_min_loop.body, h]
  | cons x xs ih =>
    intro it m ⟨it', h, hy⟩
    have := ih it' (match c x m with | .Less => x | _ => m) hy
    have hb : core.iter.traits.iterator.iter_min_loop.body iI ord it m =
        ok (cont (it', match c x m with | .Less => x | _ => m)) := by
      simp only [core.iter.traits.iterator.iter_min_loop.body, h, hc, bind_ok]
      cases hcm : c x m <;> simp [hcm]
    unfold core.iter.traits.iterator.iter_min_loop at this ⊢
    rw [loop.eq_1]
    simp only [hb, bind_ok]
    exact this

theorem iterator_min_default_yields {I Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (ord : core.cmp.Ord Item) (c : Item → Item → core.cmp.Ordering)
    (hc : ∀ x y, ord.cmp x y = ok (c x y)) (l : List Item) (it : I) (hy : Yields iI it l) :
    core.iter.traits.iterator.Iterator.min.default iI ord it = ok (minByL c l) := by
  unfold core.iter.traits.iterator.Iterator.min.default core.iter.traits.iterator.iter_min
  cases l with
  | nil =>
    obtain ⟨it', h⟩ := hy
    simp [h, minByL]
  | cons x xs =>
    obtain ⟨it', h, hy'⟩ := hy
    simp [h, minByL, iter_min_loop_yields iI ord c hc xs it' x hy']

end openmls
