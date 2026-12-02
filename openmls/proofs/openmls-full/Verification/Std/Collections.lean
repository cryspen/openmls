/- Specs of the executable collection / iterator-adapter models of
`Assumptions/{MissingStdModels,DepsModels}.lean`.

Conventions:
* Totality of a trait-instance method is a HYPOTHESIS (`EqTotal`, `OrdTotal`, ...), never an axiom;
  "pure" versions (`EqBy inst f`: `inst.eq a b = ok (f a b)`) give the functional facts.
* `@[spec]` triples `⦃⌜pre⌝⦄ f args ⦃⇓ r => ⌜post⌝⦄` are for `hax_mvcgen` (panic freedom +
  the facts callers use); the equational lemmas below them are what the triples are proved from.
* Names carry a model prefix (`hashMap_`, `hashSet_`, `bTreeSet_`, `peekable_`, ...) so as not to
  collide with the generic iterator lemmas of `Verification/Std/`. Iterators are described by
  `Yields` (`Std/Iter.lean`). -/
import OpenmlsFull.Assumptions.DepsModels
import OpenmlsFull.Verification.Std.Iter
import OpenmlsFull.Verification.Std.Triple
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace openmls

/-! ## Hypotheses on instances (definitions, not assumptions) -/

/-- `Eq::eq` of the instance never panics. -/
def EqTotal {T : Type _} (inst : core.cmp.Eq T) : Prop :=
  ∀ a b, ∃ r, inst.PartialEqInst.eq a b = ok r

/-- `Eq::eq` of the instance is the pure function `f`. -/
def EqBy {T : Type _} (inst : core.cmp.Eq T) (f : T → T → Bool) : Prop :=
  ∀ a b, inst.PartialEqInst.eq a b = ok (f a b)

theorem EqBy.total {T : Type _} {inst : core.cmp.Eq T} {f} (h : EqBy inst f) : EqTotal inst :=
  fun a b => ⟨_, h a b⟩

/-- `Ord::cmp` of the instance never panics. -/
def OrdTotal {T : Type _} (inst : core.cmp.Ord T) : Prop :=
  ∀ a b, ∃ r, inst.cmp a b = ok r

/-- `Ord::cmp` of the instance is the pure function `c`. -/
def OrdBy {T : Type _} (inst : core.cmp.Ord T) (c : T → T → core.cmp.Ordering) : Prop :=
  ∀ a b, inst.cmp a b = ok (c a b)

theorem OrdBy.total {T : Type _} {inst : core.cmp.Ord T} {c} (h : OrdBy inst c) : OrdTotal inst :=
  fun a b => ⟨_, h a b⟩

/-- `Borrow::borrow` of the instance never panics. -/
def BorrowTotal {T Q : Type _} (inst : core.borrow.Borrow T Q) : Prop :=
  ∀ x, ∃ r, inst.borrow x = ok r

/-- `Borrow::borrow` of the instance is the pure function `g`. -/
def BorrowBy {T Q : Type _} (inst : core.borrow.Borrow T Q) (g : T → Q) : Prop :=
  ∀ x, inst.borrow x = ok (g x)

/-- `Iterator::next` of the instance never panics. -/
def IterTotal {I T : Type _} (inst : core.iter.traits.iterator.Iterator I T) : Prop :=
  ∀ it, ∃ r, inst.next it = ok r

/-- `Default::default` of the instance never panics. -/
def DefaultTotal {T : Type _} (inst : core.default.Default T) : Prop :=
  ∃ r, inst.default = ok r

@[spec] theorem default_total_spec {T : Type _} (inst : core.default.Default T) :
    ⦃ ⌜ DefaultTotal inst ⌝ ⦄ inst.default ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  exact SPred.pure_elim' fun ⟨r, h⟩ => triple_iff_exists_ok.mpr ⟨r, h, trivial⟩

theorem blanket_borrow_total (T : Type) : BorrowTotal (core.borrow.Borrow.Blanket T) :=
  fun x => ⟨x, rfl⟩

theorem shared0T_borrow_total (T : Type) : BorrowTotal (core.Shared0T.Insts.CoreBorrowBorrow T) :=
  fun x => ⟨_, rfl⟩

/-! ## Pure shadows of the models -/

/-- First value whose key satisfies `p`. -/
def assocFind {K V : Type} (p : K → Bool) : List (K × V) → Option V
  | [] => none
  | (k, v) :: r => if p k then some v else assocFind p r

/-- Whether `x` is in `l` according to `f stored query`. -/
def memBy {T : Type} (f : T → T → Bool) (x : T) (l : List T) : Bool := l.any (fun y => f y x)

/-- `HashSet::from_iter` on top of `acc`: append each item not already there. -/
def dedupBy {T : Type} (f : T → T → Bool) (acc : List T) (l : List T) : List T :=
  l.foldl (fun a x => if memBy f x a then a else a ++ [x]) acc

/-- `true` iff the comparison result is `Equal`. -/
def ordIsEq : core.cmp.Ordering → Bool
  | .Equal => true
  | _ => false

/-- Pure shadow of `sortedInsert`. -/
def sortedInsertPure {T : Type} (c : T → T → core.cmp.Ordering) (x : T) :
    List T → Bool × List T
  | [] => (true, [x])
  | y :: ys =>
    match c x y with
    | .Less => (true, x :: y :: ys)
    | .Equal => (false, y :: ys)
    | .Greater => ((sortedInsertPure c x ys).1, y :: (sortedInsertPure c x ys).2)

/-! ## `listMemBy` (`HashSet` / `HashMap` membership) -/

theorem listMemBy_pure {T Q : Type} {eq : T → Q → RustM Bool} {f : T → Q → Bool} {x : Q}
    (h : ∀ y, eq y x = ok (f y x)) : ∀ l : List T, listMemBy eq x l = ok (l.any (f · x))
  | [] => by simp [listMemBy]
  | y :: ys => by
    simp only [listMemBy, h y, bind_ok, List.any_cons]
    cases f y x <;> simp [listMemBy_pure h ys]

theorem listMemBy_total {T Q : Type} {eq : T → Q → RustM Bool} {x : Q}
    (h : ∀ y, ∃ r, eq y x = ok r) : ∀ l : List T, ∃ r, listMemBy eq x l = ok r
  | [] => ⟨false, by simp [listMemBy]⟩
  | y :: ys => by
    obtain ⟨b, hb⟩ := h y
    obtain ⟨r, hr⟩ := listMemBy_total h ys
    refine ⟨if b then true else r, ?_⟩
    simp only [listMemBy, hb, bind_ok]
    cases b <;> simp [hr]

/-! ## `HashSet::contains` / `insert` -/

section HashSet
variable {T S A Q H : Type}

theorem hashSet_contains_pure (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) (B : core.borrow.Borrow T Q) (hQ : core.hash.Hash Q)
    (eqQ : core.cmp.Eq Q) {g : T → Q} {f : Q → Q → Bool} (hb : BorrowBy B g) (he : EqBy eqQ f)
    (s : std.collections.hash.set.HashSet T S A) (x : Q) :
    std.collections.hash.set.HashSet.contains eqT hT bh B hQ eqQ s x
      = ok (s.elems.any fun y => f (g y) x) := by
  unfold std.collections.hash.set.HashSet.contains
  exact listMemBy_pure (f := fun y x => f (g y) x) (fun y => by simp only [hb y, bind_ok, he (g y) x]) _

/-- `contains` iff member: the queried `x` equals (by `f`) the borrow of some element. -/
theorem hashSet_contains_iff (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) (B : core.borrow.Borrow T Q) (hQ : core.hash.Hash Q)
    (eqQ : core.cmp.Eq Q) {g : T → Q} {f : Q → Q → Bool} (hb : BorrowBy B g) (he : EqBy eqQ f)
    (s : std.collections.hash.set.HashSet T S A) (x : Q) :
    std.collections.hash.set.HashSet.contains eqT hT bh B hQ eqQ s x = ok true
      ↔ ∃ y ∈ s.elems, f (g y) x = true := by
  rw [hashSet_contains_pure eqT hT bh B hQ eqQ hb he]
  simp

@[spec] theorem hashSet_contains_spec (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) (B : core.borrow.Borrow T Q) (hQ : core.hash.Hash Q)
    (eqQ : core.cmp.Eq Q) (s : std.collections.hash.set.HashSet T S A) (x : Q) :
    ⦃ ⌜ BorrowTotal B ∧ EqTotal eqQ ⌝ ⦄
    std.collections.hash.set.HashSet.contains eqT hT bh B hQ eqQ s x
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply RustM.triple_of_pre
  rintro ⟨hb, he⟩
  apply triple_of_ok_exists
  unfold std.collections.hash.set.HashSet.contains
  obtain ⟨r, hr⟩ := listMemBy_total (eq := fun y x => do
      let y ← B.borrow y
      eqQ.PartialEqInst.eq y x) (x := x) (fun y => by
    obtain ⟨b, hb'⟩ := hb y
    obtain ⟨r, hr⟩ := he b x
    exact ⟨r, by simp only [hb', bind_ok, hr]⟩) s.elems
  exact ⟨r, hr, trivial⟩

theorem hashSet_insert_pure (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) {f : T → T → Bool} (he : EqBy eqT f)
    (s : std.collections.hash.set.HashSet T S A) (x : T) :
    std.collections.hash.set.HashSet.insert eqT hT bh s x
      = ok (if memBy f x s.elems then (false, s) else (true, ⟨s.elems ++ [x]⟩)) := by
  unfold std.collections.hash.set.HashSet.insert
  rw [listMemBy_pure (f := f) (fun y => he y x)]
  simp only [bind_ok, memBy]
  by_cases hm : (s.elems.any (f · x)) = true <;> simp [hm]

@[spec] theorem hashSet_insert_spec (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) (s : std.collections.hash.set.HashSet T S A) (x : T) :
    ⦃ ⌜ EqTotal eqT ⌝ ⦄ std.collections.hash.set.HashSet.insert eqT hT bh s x
    ⦃ ⇓ r => ⌜ r.2.elems = s.elems ∨ r.2.elems = s.elems ++ [x] ⌝ ⦄ := by
  apply RustM.triple_of_pre
  intro he
  apply triple_of_ok_exists
  unfold std.collections.hash.set.HashSet.insert
  obtain ⟨r, hr⟩ := listMemBy_total (eq := eqT.PartialEqInst.eq) (x := x) (fun y => he y x) s.elems
  rw [hr]
  cases r <;> simp

/-- After `insert x`, the set contains `x` (`f` reflexive at `x`, identity borrow). -/
theorem hashSet_contains_insert (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) {f : T → T → Bool} (he : EqBy eqT f) (hrefl : ∀ x, f x x = true)
    (s s' : std.collections.hash.set.HashSet T S A) (x : T) (b : Bool)
    (h : std.collections.hash.set.HashSet.insert eqT hT bh s x = ok (b, s')) :
    std.collections.hash.set.HashSet.contains eqT hT bh (core.borrow.Borrow.Blanket T) hT eqT s' x
      = ok true := by
  rw [hashSet_insert_pure eqT hT bh he] at h
  rw [hashSet_contains_iff eqT hT bh (core.borrow.Borrow.Blanket T) hT eqT (g := id) (f := f)
    (fun x => rfl) he]
  by_cases hm : memBy f x s.elems = true
  · simp only [hm, ite_true, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simpa [memBy] using hm
  · simp only [hm, ite_false, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨x, by simp, hrefl x⟩

end HashSet

/-! ## `HashSet::from_iter` -/

section FromIter
variable {I T : Type}

theorem hashSetCollectStep_pure {eq : T → T → RustM Bool} {f : T → T → Bool}
    (h : ∀ a b, eq a b = ok (f a b)) (acc : List T) (x : T) :
    hashSetCollectStep eq acc x = ok (if memBy f x acc then acc else acc ++ [x]) := by
  unfold hashSetCollectStep
  rw [listMemBy_pure (f := f) (fun y => h y x)]
  simp only [bind_ok, memBy]
  by_cases hm : (acc.any (f · x)) = true <;> simp [hm]

theorem hashSetCollect_unfold (eq : T → T → RustM Bool)
    (inst : core.iter.traits.iterator.Iterator I T) (it : I) (acc : List T) :
    hashSetCollect eq inst it acc = (do
      let (o, it1) ← inst.next it
      match o with
      | core.option.Option.Some x =>
        let acc1 ← hashSetCollectStep eq acc x
        hashSetCollect eq inst it1 acc1
      | core.option.Option.None => ok acc) := by
  unfold hashSetCollect
  rw [loop.eq_1]
  simp only [Aeneas.Std.bind_assoc]
  congr 1
  funext p
  obtain ⟨o, it1⟩ := p
  cases o <;> simp

/-- The loop of `from_iter`, on a pure `eq`: the items are deduplicated by `f`. -/
theorem hashSetCollect_pure {eq : T → T → RustM Bool} {f : T → T → Bool}
    (h : ∀ a b, eq a b = ok (f a b)) (inst : core.iter.traits.iterator.Iterator I T) :
    ∀ (l : List T) (it : I) (acc : List T), Yields inst it l →
      hashSetCollect eq inst it acc = ok (dedupBy f acc l)
  | [], it, acc, ⟨it', hn⟩ => by
    rw [hashSetCollect_unfold]; simp [hn, dedupBy]
  | x :: xs, it, acc, ⟨it', hn, hy⟩ => by
    rw [hashSetCollect_unfold]
    simp only [hn, bind_ok, bind_tc_ok, core.option.Option.Some, hashSetCollectStep_pure h]
    show hashSetCollect eq inst it' _ = _
    rw [hashSetCollect_pure h inst xs it' _ hy]
    simp [dedupBy]

/-- Totality of `eq` only: the loop terminates, with a sub-list of the items of `acc ++ l`. -/
theorem hashSetCollect_total {eq : T → T → RustM Bool} (h : ∀ a b, ∃ r, eq a b = ok r)
    (inst : core.iter.traits.iterator.Iterator I T) :
    ∀ (l : List T) (it : I) (acc : List T), Yields inst it l →
      ∃ r, hashSetCollect eq inst it acc = ok r ∧ r.length ≤ acc.length + l.length ∧
        ∀ z ∈ r, z ∈ acc ∨ z ∈ l
  | [], it, acc, ⟨it', hn⟩ => ⟨acc, by rw [hashSetCollect_unfold]; simp [hn], by simp, by simp⟩
  | x :: xs, it, acc, ⟨it', hn, hy⟩ => by
    obtain ⟨m, hm⟩ := listMemBy_total (eq := eq) (x := x) (fun y => h y x) acc
    have hstep : hashSetCollectStep eq acc x = ok (if m then acc else acc ++ [x]) := by
      simp [hashSetCollectStep, hm]
    obtain ⟨r, hr, hlen, hmem⟩ := hashSetCollect_total h inst xs it' (if m then acc else acc ++ [x]) hy
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [hashSetCollect_unfold]; simp only [hn, bind_ok, bind_tc_ok, core.option.Option.Some]
      show (hashSetCollectStep eq acc x >>= fun acc1 => hashSetCollect eq inst it' acc1) = ok r
      rw [hstep]; simpa using hr
    · cases m <;> simp at hlen ⊢ <;> omega
    · intro z hz
      rcases hmem z hz with h1 | h1
      · cases m <;> simp at h1
        · rcases h1 with h1 | h1 <;> simp [h1]
        · simp [h1]
      · simp [h1]

/-- Every kept item was yielded (`f` reflexive: every yielded item is represented). -/
theorem dedupBy_mono {f : T → T → Bool} :
    ∀ (l acc : List T), ∀ y ∈ acc, y ∈ dedupBy f acc l
  | [], acc, y, hy => by simpa [dedupBy] using hy
  | x :: xs, acc, y, hy => by
    simp only [dedupBy, List.foldl_cons]
    have := dedupBy_mono (f := f) xs (if memBy f x acc then acc else acc ++ [x]) y
      (by split <;> simp [hy])
    simpa [dedupBy] using this

theorem dedupBy_covers {f : T → T → Bool} (hrefl : ∀ x, f x x = true) :
    ∀ (l acc : List T), ∀ x ∈ l, ∃ y ∈ dedupBy f acc l, f y x = true
  | [], acc, x, hx => by simp at hx
  | z :: zs, acc, x, hx => by
    simp only [dedupBy, List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have hz : ∃ y ∈ (if memBy f x acc then acc else acc ++ [x]), f y x = true := by
        by_cases hm : memBy f x acc = true
        · simp only [hm, ite_true]
          simpa [memBy] using hm
        · simp only [hm, ite_false]; exact ⟨x, by simp, hrefl x⟩
      obtain ⟨y, hy, hf⟩ := hz
      exact ⟨y, dedupBy_mono (f := f) zs _ y hy, hf⟩
    · have := dedupBy_covers hrefl zs (if memBy f z acc then acc else acc ++ [z]) x hx
      simpa [dedupBy] using this

theorem dedupBy_subset {f : T → T → Bool} :
    ∀ (l acc : List T), ∀ z ∈ dedupBy f acc l, z ∈ acc ∨ z ∈ l
  | [], acc, z, hz => by simpa [dedupBy] using hz
  | x :: xs, acc, z, hz => by
    simp only [dedupBy, List.foldl_cons] at hz
    rcases dedupBy_subset (f := f) xs _ z (by simpa [dedupBy] using hz) with h | h
    · by_cases hm : memBy f x acc = true
      · simp only [hm, ite_true] at h; exact Or.inl h
      · simp [hm] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])

variable {S Hs Clause4 : Type}

/-- `from_iter` = the deduplication (by `f`) of the yielded list. -/
theorem hashSet_from_iter_pure (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S Hs) (dflt : core.default.Default S)
    (II : core.iter.traits.collect.IntoIterator I T Clause4) {f : T → T → Bool}
    (he : EqBy eqT f) (i : I) (it : Clause4) (l : List T)
    (hi : II.into_iter i = ok it) (hy : Yields II.iteratorIteratorInst it l) :
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter
      eqT hT bh dflt II i = ok ⟨dedupBy f [] l⟩ := by
  unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter
  simp only [hi, bind_ok]
  rw [hashSetCollect_pure he II.iteratorIteratorInst l it [] hy]
  simp

/-- Panic freedom of `from_iter`: the iterator yields some finite list and `eq` is total. -/
@[spec] theorem hashSet_from_iter_spec (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S Hs) (dflt : core.default.Default S)
    (II : core.iter.traits.collect.IntoIterator I T Clause4) (i : I) :
    ⦃ ⌜ EqTotal eqT ∧ ∃ it l, II.into_iter i = ok it ∧ Yields II.iteratorIteratorInst it l ⌝ ⦄
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter
      eqT hT bh dflt II i
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply RustM.triple_of_pre
  rintro ⟨he, it, l, hi, hy⟩
  apply triple_of_ok_exists
  unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter
  obtain ⟨r, hr, -, -⟩ := hashSetCollect_total (eq := eqT.PartialEqInst.eq) he
    II.iteratorIteratorInst l it [] hy
  exact ⟨⟨r⟩, by simp [hi, hr], trivial⟩

end FromIter

/-! ## `HashSet::intersection`, `Intersection::next`, `btree_map::Iter::next` -/

theorem listFilterMemBy_pure {T : Type} {eq : T → T → RustM Bool} {f : T → T → Bool}
    (h : ∀ a b, eq a b = ok (f a b)) (other : List T) :
    ∀ l : List T, listFilterMemBy eq other l = ok (l.filter (fun x => memBy f x other))
  | [] => by simp [listFilterMemBy]
  | x :: xs => by
    simp only [listFilterMemBy, listMemBy_pure (f := f) (fun y => h y x) other, bind_ok,
      listFilterMemBy_pure h other xs, memBy, List.filter_cons]
    try (by_cases hm : (other.any (f · x)) = true <;> simp [hm])

theorem listFilterMemBy_total {T : Type} {eq : T → T → RustM Bool}
    (h : ∀ a b, ∃ r, eq a b = ok r) (other : List T) :
    ∀ l : List T, ∃ r, listFilterMemBy eq other l = ok r ∧ r.length ≤ l.length ∧ ∀ z ∈ r, z ∈ l
  | [] => ⟨[], by simp [listFilterMemBy], by simp, by simp⟩
  | x :: xs => by
    obtain ⟨b, hb⟩ := listMemBy_total (eq := eq) (x := x) (fun y => h y x) other
    obtain ⟨r, hr, hl, hz⟩ := listFilterMemBy_total h other xs
    refine ⟨if b then x :: r else r, ?_, ?_, ?_⟩
    · simp [listFilterMemBy, hb, hr]
    · cases b <;> simp <;> omega
    · intro z hz'
      cases b <;> simp at hz' ⊢
      · exact Or.inr (hz z hz')
      · rcases hz' with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (hz z h1)

section Intersection
variable {T S A H : Type}

theorem hashSet_intersection_pure (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) {f : T → T → Bool} (he : EqBy eqT f)
    (s t : std.collections.hash.set.HashSet T S A) :
    std.collections.hash.set.HashSet.intersection eqT hT bh s t
      = ok ⟨s.elems.filter (fun x => memBy f x t.elems)⟩ := by
  unfold std.collections.hash.set.HashSet.intersection
  simp only [listFilterMemBy_pure he, bind_ok]

@[spec] theorem hashSet_intersection_spec (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) (s t : std.collections.hash.set.HashSet T S A) :
    ⦃ ⌜ EqTotal eqT ⌝ ⦄ std.collections.hash.set.HashSet.intersection eqT hT bh s t
    ⦃ ⇓ r => ⌜ r.items.length ≤ s.elems.length ∧ ∀ z ∈ r.items, z ∈ s.elems ⌝ ⦄ := by
  apply RustM.triple_of_pre
  intro he
  apply triple_of_ok_exists
  unfold std.collections.hash.set.HashSet.intersection
  obtain ⟨r, hr, h1, h2⟩ := listFilterMemBy_total (eq := eqT.PartialEqInst.eq) he t.elems s.elems
  exact ⟨_, by simp only [hr, bind_ok], h1, h2⟩

/-- `Intersection::next` yields the stored items, in order, then stops. -/
theorem hashSet_intersection_yields (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) :
    ∀ (l : List T), Yields
      (std.collections.hash.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT A eqT hT bh)
      (⟨l⟩ : std.collections.hash.set.Intersection T S A) l
  | [] => ⟨_, rfl⟩
  | x :: xs => ⟨_, rfl, hashSet_intersection_yields eqT hT bh xs⟩

@[spec] theorem hashSet_intersection_next_spec (eqT : core.cmp.Eq T) (hT : core.hash.Hash T)
    (bh : core.hash.BuildHasher S H) (it : std.collections.hash.set.Intersection T S A) :
    ⦃ ⌜ True ⌝ ⦄
    std.collections.hash.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      eqT hT bh it
    ⦃ ⇓ r => ⌜ True ⌝ ⦄ := by
  apply triple_of_ok_exists
  unfold std.collections.hash.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
  cases it with | mk l => cases l <;> exact ⟨_, rfl, trivial⟩

end Intersection

/-- `btree_map::Iter::next` yields the entries, in order. -/
theorem bTreeMap_iter_yields {K V : Type} :
    ∀ (l : List (K × V)), Yields
      (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V)
      (⟨l⟩ : alloc.collections.btree.map.Iter K V) l
  | [] => ⟨_, rfl⟩
  | x :: xs => ⟨_, rfl, bTreeMap_iter_yields xs⟩

/-- `BTreeMap::new` then `iter` yields nothing; `iter` of a map yields its entries. -/
@[spec] theorem bTreeMap_new_spec (K V : Type) :
    ⦃ ⌜ True ⌝ ⦄ alloc.collections.btree.map.BTreeMapKVGlobal.new K V
    ⦃ ⇓ m => ⌜ m.entries = [] ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

@[spec] theorem bTreeMap_iter_spec {K V A : Type} (ac : core.alloc.AllocatorClone A)
    (m : alloc.collections.btree.map.BTreeMap K V A) :
    ⦃ ⌜ True ⌝ ⦄ alloc.collections.btree.map.BTreeMap.iter ac m
    ⦃ ⇓ it => ⌜ it.items = m.entries ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

theorem bTreeMap_iter_new_yields {K V A : Type} (ac : core.alloc.AllocatorClone A)
    (m : alloc.collections.btree.map.BTreeMap K V A) :
    ∃ it, alloc.collections.btree.map.BTreeMap.iter ac m = ok it ∧
      Yields
        (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V)
        it m.entries :=
  ⟨_, rfl, bTreeMap_iter_yields _⟩

/-! ## `HashMap` -/

section HashMap
variable {K V S A Q H : Type}

theorem hashMapGet_pure {eq : K → Q → RustM Bool} {f : K → Q → Bool} {q : Q}
    (h : ∀ k, eq k q = ok (f k q)) :
    ∀ l : List (K × V), hashMapGet eq q l = ok (assocFind (f · q) l)
  | [] => by simp [hashMapGet, assocFind]
  | (k, v) :: r => by
    simp only [hashMapGet, h k, bind_ok, assocFind]
    by_cases hb : f k q = true <;> simp [hb, hashMapGet_pure h r]

theorem hashMapGet_total {eq : K → Q → RustM Bool} {q : Q}
    (h : ∀ k, ∃ r, eq k q = ok r) :
    ∀ l : List (K × V), ∃ r, hashMapGet eq q l = ok r
  | [] => ⟨none, by simp [hashMapGet]⟩
  | (k, v) :: r => by
    obtain ⟨b, hb⟩ := h k
    obtain ⟨o, ho⟩ := hashMapGet_total h r
    refine ⟨if b then some v else o, ?_⟩
    simp only [hashMapGet, hb, bind_ok]
    cases b <;> simp [ho]

theorem hashMap_get_pure (eqK : core.cmp.Eq K) (hK : core.hash.Hash K)
    (bh : core.hash.BuildHasher S H) (B : core.borrow.Borrow K Q) (hQ : core.hash.Hash Q)
    (eqQ : core.cmp.Eq Q) {g : K → Q} {f : Q → Q → Bool} (hb : BorrowBy B g) (he : EqBy eqQ f)
    (m : std.collections.hash.map.HashMap K V S A) (q : Q) :
    std.collections.hash.map.HashMap.get eqK hK bh B hQ eqQ m q
      = ok (assocFind (fun k => f (g k) q) m.entries) := by
  unfold std.collections.hash.map.HashMap.get
  exact hashMapGet_pure (f := fun k q => f (g k) q) (fun k => by simp only [hb k, bind_ok, he (g k) q]) _

@[spec] theorem hashMap_get_spec (eqK : core.cmp.Eq K) (hK : core.hash.Hash K)
    (bh : core.hash.BuildHasher S H) (B : core.borrow.Borrow K Q) (hQ : core.hash.Hash Q)
    (eqQ : core.cmp.Eq Q) (m : std.collections.hash.map.HashMap K V S A) (q : Q) :
    ⦃ ⌜ BorrowTotal B ∧ EqTotal eqQ ⌝ ⦄
    std.collections.hash.map.HashMap.get eqK hK bh B hQ eqQ m q
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply RustM.triple_of_pre
  rintro ⟨hb, he⟩
  apply triple_of_ok_exists
  unfold std.collections.hash.map.HashMap.get
  obtain ⟨r, hr⟩ := hashMapGet_total (eq := fun k q => do
      let k' ← B.borrow k
      eqQ.PartialEqInst.eq k' q) (q := q) (fun k => by
    obtain ⟨b, hb'⟩ := hb k
    obtain ⟨r, hr⟩ := he b q
    exact ⟨r, by simp only [hb', bind_ok, hr]⟩) m.entries
  exact ⟨r, hr, trivial⟩

/-- Pure shadow of `hashMapInsert`. -/
def hashMapInsertPure (p : K → Bool) (k : K) (v : V) : List (K × V) → Option V × List (K × V)
  | [] => (none, [(k, v)])
  | (k', v') :: rest =>
    if p k' then (some v', (k', v) :: rest)
    else ((hashMapInsertPure p k v rest).1, (k', v') :: (hashMapInsertPure p k v rest).2)

theorem hashMapInsert_pure {eq : K → K → RustM Bool} {f : K → K → Bool} {k : K}
    (h : ∀ k', eq k' k = ok (f k' k)) (v : V) :
    ∀ l : List (K × V), hashMapInsert eq k v l = ok (hashMapInsertPure (f · k) k v l)
  | [] => by simp [hashMapInsert, hashMapInsertPure]
  | (k', v') :: rest => by
    simp only [hashMapInsert, h k', bind_ok, hashMapInsertPure]
    (by_cases hb : f k' k = true <;> simp [hb, hashMapInsert_pure h v rest]) <;> rfl

theorem hashMapInsertPure_length (p : K → Bool) (k : K) (v : V) :
    ∀ l : List (K × V), (hashMapInsertPure p k v l).2.length
      = l.length + (if (hashMapInsertPure p k v l).1.isNone then 1 else 0)
  | [] => by simp [hashMapInsertPure]
  | (k', v') :: rest => by
    simp only [hashMapInsertPure]
    split
    · simp
    · simp [hashMapInsertPure_length p k v rest]; omega

/-- `insert` returns what `get` returned just before. -/
theorem hashMapInsertPure_fst (p : K → Bool) (k : K) (v : V) :
    ∀ l : List (K × V), (hashMapInsertPure p k v l).1 = assocFind p l
  | [] => by simp [hashMapInsertPure, assocFind]
  | (k', v') :: rest => by
    simp only [hashMapInsertPure, assocFind]
    split <;> simp [hashMapInsertPure_fst p k v rest, *]

/-- `get` after `insert`: the queried key `k` (with `p = (f · k)`, `f k k = true`) finds `v`. -/
theorem hashMapInsertPure_get (f : K → K → Bool) (k : K) (v : V) (hrefl : f k k = true) :
    ∀ l : List (K × V), assocFind (f · k) (hashMapInsertPure (f · k) k v l).2 = some v
  | [] => by simp [hashMapInsertPure, assocFind, hrefl]
  | (k', v') :: rest => by
    by_cases hp : f k' k = true
    · simp [hashMapInsertPure, assocFind, hp]
    · simp [hashMapInsertPure, assocFind, hp, hashMapInsertPure_get f k v hrefl rest]

theorem hashMap_insert_pure (eqK : core.cmp.Eq K) (hK : core.hash.Hash K)
    (bh : core.hash.BuildHasher S H) {f : K → K → Bool} (he : EqBy eqK f)
    (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) :
    std.collections.hash.map.HashMap.insert eqK hK bh m k v
      = ok ((hashMapInsertPure (f · k) k v m.entries).1,
            ⟨(hashMapInsertPure (f · k) k v m.entries).2⟩) := by
  unfold std.collections.hash.map.HashMap.insert
  simp only [hashMapInsert_pure (f := f) (fun k' => he k' k), bind_ok]
  rfl

/-- `get` after `insert` (same key, identity borrow, `f` reflexive at `k`). -/
theorem hashMap_get_insert (eqK : core.cmp.Eq K) (hK : core.hash.Hash K)
    (bh : core.hash.BuildHasher S H) {f : K → K → Bool} (he : EqBy eqK f)
    (m m' : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) (o : Option V)
    (hrefl : f k k = true)
    (h : std.collections.hash.map.HashMap.insert eqK hK bh m k v = ok (o, m')) :
    std.collections.hash.map.HashMap.get eqK hK bh (core.borrow.Borrow.Blanket K) hK eqK m' k
      = ok (some v) := by
  rw [hashMap_insert_pure eqK hK bh he] at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rw [hashMap_get_pure eqK hK bh (core.borrow.Borrow.Blanket K) hK eqK (g := id) (f := f)
    (fun x => rfl) he]
  simpa using congrArg ok (hashMapInsertPure_get f k v hrefl m.entries)

/-- `insert` returns the old value `get` finds. -/
theorem hashMap_insert_old (eqK : core.cmp.Eq K) (hK : core.hash.Hash K)
    (bh : core.hash.BuildHasher S H) {f : K → K → Bool} (he : EqBy eqK f)
    (m m' : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) (o : Option V)
    (h : std.collections.hash.map.HashMap.insert eqK hK bh m k v = ok (o, m')) :
    std.collections.hash.map.HashMap.get eqK hK bh (core.borrow.Borrow.Blanket K) hK eqK m k
      = ok o := by
  rw [hashMap_insert_pure eqK hK bh he] at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [hashMap_get_pure eqK hK bh (core.borrow.Borrow.Blanket K) hK eqK (g := id) (f := f)
    (fun x => rfl) he, hashMapInsertPure_fst]
  rfl

@[spec] theorem hashMap_insert_spec (eqK : core.cmp.Eq K) (hK : core.hash.Hash K)
    (bh : core.hash.BuildHasher S H) (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) :
    ⦃ ⌜ EqTotal eqK ⌝ ⦄ std.collections.hash.map.HashMap.insert eqK hK bh m k v
    ⦃ ⇓ r => ⌜ r.2.entries.length ≤ m.entries.length + 1 ⌝ ⦄ := by
  apply RustM.triple_of_pre
  intro he
  apply triple_of_ok_exists
  unfold std.collections.hash.map.HashMap.insert
  have key : ∀ l : List (K × V), ∃ o l', hashMapInsert eqK.PartialEqInst.eq k v l = ok (o, l') ∧
      l'.length ≤ l.length + 1 := by
    intro l
    induction l with
    | nil => exact ⟨none, [(k, v)], by simp [hashMapInsert], by simp⟩
    | cons x rest ih =>
      obtain ⟨k', v'⟩ := x
      obtain ⟨b, hb⟩ := he k' k
      obtain ⟨o, l', hl, hlen⟩ := ih
      by_cases hbb : b = true
      · subst hbb
        exact ⟨some v', (k', v) :: rest, by simp [hashMapInsert, hb], by simp⟩
      · have : b = false := by simpa using hbb
        subst this
        exact ⟨o, (k', v') :: l', by simp [hashMapInsert, hb, hl], by simp; omega⟩
  obtain ⟨o, l', hl, hlen⟩ := key m.entries
  exact ⟨(o, ⟨l'⟩), by simp [hl], hlen⟩

/-- `entry`: splits the map; putting the unchanged entry back gives the map again. -/
theorem hashMapSplit_pure {eq : K → K → RustM Bool} {f : K → K → Bool} {k : K}
    (h : ∀ k', eq k' k = ok (f k' k)) :
    ∀ l : List (K × V), ∃ r, hashMapSplit eq k l = ok r ∧
      (match r with
       | none => ∀ x ∈ l, f x.1 k = false
       | some (bf, kv, af) => bf ++ kv :: af = l ∧ f kv.1 k = true ∧ ∀ x ∈ bf, f x.1 k = false)
  | [] => ⟨none, by simp [hashMapSplit], by simp⟩
  | x :: rest => by
    obtain ⟨r, hr, hm⟩ := hashMapSplit_pure h rest
    by_cases hx : f x.1 k = true
    · exact ⟨some ([], x, rest), by simp [hashMapSplit, h, hx], by simp [hx]⟩
    · have hx' : f x.1 k = false := by simpa using hx
      cases r with
      | none => exact ⟨none, by simp [hashMapSplit, h, hx', hr], by simp [hx']; simpa using hm⟩
      | some t =>
        obtain ⟨bf, kv, af⟩ := t
        obtain ⟨h1, h2, h3⟩ := hm
        refine ⟨some (x :: bf, kv, af), by simp [hashMapSplit, h, hx', hr], ?_⟩
        dsimp only
        refine ⟨by simp [h1], h2, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with e | e
        · subst e; exact hx'
        · exact h3 y e

theorem hashMapSplit_total {eq : K → K → RustM Bool} {k : K}
    (h : ∀ k', ∃ r, eq k' k = ok r) :
    ∀ l : List (K × V), ∃ r, hashMapSplit eq k l = ok r ∧
      (∀ t, r = some t → t.1 ++ t.2.1 :: t.2.2 = l)
  | [] => ⟨none, by simp [hashMapSplit], by simp⟩
  | x :: rest => by
    obtain ⟨b, hb⟩ := h x.1
    obtain ⟨r, hr, hm⟩ := hashMapSplit_total h rest
    by_cases hbb : b = true
    · subst hbb; exact ⟨some ([], x, rest), by simp [hashMapSplit, hb], by simp⟩
    · have : b = false := by simpa using hbb
      subst this
      cases r with
      | none => exact ⟨none, by simp [hashMapSplit, hb, hr], by simp⟩
      | some t =>
        obtain ⟨bf, kv, af⟩ := t
        exact ⟨some (x :: bf, kv, af), by simp [hashMapSplit, hb, hr],
          by intro t ht; simp at ht; subst ht; have := hm _ rfl; simp at this ⊢; exact this⟩

/-- `HashMap::entry` is total, and putting the entry back unchanged gives the same map. -/
@[spec] theorem hashMap_entry_spec (eqK : core.cmp.Eq K) (hK : core.hash.Hash K)
    (bh : core.hash.BuildHasher S H) (m : std.collections.hash.map.HashMap K V S A) (k : K) :
    ⦃ ⌜ EqTotal eqK ⌝ ⦄ std.collections.hash.map.HashMap.entry eqK hK bh m k
    ⦃ ⇓ r => ⌜ r.2 r.1 = m ⌝ ⦄ := by
  apply RustM.triple_of_pre
  intro he
  apply triple_of_ok_exists
  unfold std.collections.hash.map.HashMap.entry
  obtain ⟨r, hr, hm⟩ := hashMapSplit_total (eq := eqK.PartialEqInst.eq) (k := k) (fun k' => he k' k) m.entries
  rw [hr]
  cases r with
  | none => exact ⟨(.Vacant ⟨m.entries, k, none⟩, hashMapOfEntry), by simp, by simp [hashMapOfEntry]⟩
  | some t =>
    obtain ⟨bf, kv, af⟩ := t
    refine ⟨(.Occupied ⟨bf, kv, af⟩, hashMapOfEntry), by simp, ?_⟩
    have := hm _ rfl
    simp only [hashMapOfEntry]
    cases m
    simp_all

/-- `Vacant` entry: after `VacantEntry::insert v` and putting the entry back, `(k, v)` is
appended. -/
theorem hashMap_vacantEntry_insert (e : std.collections.hash.map.VacantEntry K V A) (v : V) :
    ∃ r, std.collections.hash.map.VacantEntry.insert e v = ok r ∧ r.1 = v ∧
      (hashMapOfEntry (S := S) (.Vacant (r.2 v)) : std.collections.hash.map.HashMap K V S A).entries
        = e.entries ++ [(e.key, v)] :=
  ⟨_, rfl, rfl, rfl⟩

theorem hashMap_occupiedEntry_get (e : std.collections.hash.map.OccupiedEntry K V A) :
    std.collections.hash.map.OccupiedEntry.get e = ok e.kv.2 := rfl

theorem hashMap_occupiedEntry_insert (e : std.collections.hash.map.OccupiedEntry K V A) (v : V) :
    ∃ r, std.collections.hash.map.OccupiedEntry.insert e v = ok r ∧ r.1 = e.kv.2 ∧
      (hashMapOfEntry (S := S) (.Occupied (r.2.2 r.2.1)) :
        std.collections.hash.map.HashMap K V S A).entries = e.before ++ (e.kv.1, v) :: e.after :=
  ⟨_, rfl, rfl, rfl⟩

@[spec] theorem hashMap_vacantEntry_insert_spec (e : std.collections.hash.map.VacantEntry K V A) (v : V) :
    ⦃ ⌜ True ⌝ ⦄ std.collections.hash.map.VacantEntry.insert e v ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, trivial⟩

@[spec] theorem hashMap_occupiedEntry_get_spec (e : std.collections.hash.map.OccupiedEntry K V A) :
    ⦃ ⌜ True ⌝ ⦄ std.collections.hash.map.OccupiedEntry.get e ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, trivial⟩

@[spec] theorem hashMap_occupiedEntry_insert_spec (e : std.collections.hash.map.OccupiedEntry K V A) (v : V) :
    ⦃ ⌜ True ⌝ ⦄ std.collections.hash.map.OccupiedEntry.insert e v ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, trivial⟩

@[spec] theorem hashMap_new_spec (K V : Type) :
    ⦃ ⌜ True ⌝ ⦄ std.collections.hash.map.HashMapKVRandomStateGlobal.new K V
    ⦃ ⇓ m => ⌜ m.entries = [] ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

@[spec] theorem hashMap_default_spec (K V : Type) {S : Type} (d : core.default.Default S) :
    ⦃ ⌜ True ⌝ ⦄ std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V d
    ⦃ ⇓ m => ⌜ m.entries = [] ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

end HashMap

/-! ## `BTreeSet` -/

section BTreeSet
variable {T A : Type}

theorem sortedMem_pure {Q : Type} {cmp : T → Q → RustM core.cmp.Ordering}
    {c : T → Q → core.cmp.Ordering} {x : Q} (h : ∀ y, cmp y x = ok (c y x)) :
    ∀ l : List T, sortedMem cmp x l = ok (l.any (fun y => ordIsEq (c y x)))
  | [] => by simp [sortedMem]
  | y :: ys => by
    simp only [sortedMem, h y, bind_ok, List.any_cons]
    cases hc : c y x <;> simp [ordIsEq, hc, sortedMem_pure h ys]

theorem sortedMem_total {Q : Type} {cmp : T → Q → RustM core.cmp.Ordering} {x : Q}
    (h : ∀ y, ∃ r, cmp y x = ok r) :
    ∀ l : List T, ∃ r, sortedMem cmp x l = ok r
  | [] => ⟨false, by simp [sortedMem]⟩
  | y :: ys => by
    obtain ⟨o, ho⟩ := h y
    obtain ⟨r, hr⟩ := sortedMem_total h ys
    cases o
    · exact ⟨r, by simp [sortedMem, ho, hr]⟩
    · exact ⟨true, by simp [sortedMem, ho]⟩
    · exact ⟨r, by simp [sortedMem, ho, hr]⟩

theorem sortedInsert_pure {cmp : T → T → RustM core.cmp.Ordering} {c : T → T → core.cmp.Ordering}
    (h : ∀ a b, cmp a b = ok (c a b)) (x : T) :
    ∀ l : List T, sortedInsert cmp x l = ok (sortedInsertPure c x l)
  | [] => by simp [sortedInsert, sortedInsertPure]
  | y :: ys => by
    simp only [sortedInsert, h x y, bind_ok, sortedInsertPure]
    (cases c x y <;> simp [sortedInsert_pure h x ys]) <;> rfl

theorem sortedInsert_total {cmp : T → T → RustM core.cmp.Ordering}
    (h : ∀ a b, ∃ r, cmp a b = ok r) (x : T) :
    ∀ l : List T, ∃ b l', sortedInsert cmp x l = ok (b, l') ∧ l'.length ≤ l.length + 1 ∧
      (∀ z ∈ l, z ∈ l') ∧ ∀ z ∈ l', z = x ∨ z ∈ l
  | [] => ⟨true, [x], by simp [sortedInsert], by simp, by simp, by simp⟩
  | y :: ys => by
    obtain ⟨o, ho⟩ := h x y
    obtain ⟨b, l', hl, hlen, hsup, hsub⟩ := sortedInsert_total h x ys
    cases o
    · exact ⟨true, x :: y :: ys, by simp [sortedInsert, ho], by simp, by intro z hz; simp only [List.mem_cons] at hz ⊢; tauto,
        by intro z hz; simp only [List.mem_cons] at hz ⊢; tauto⟩
    · exact ⟨false, y :: ys, by simp [sortedInsert, ho], by simp, by intro z hz; simp only [List.mem_cons] at hz ⊢; tauto,
        by intro z hz; simp only [List.mem_cons] at hz ⊢; tauto⟩
    · refine ⟨b, y :: l', by simp [sortedInsert, ho, hl], by simp; omega, ?_, ?_⟩
      · intro z hz; simp at hz ⊢; rcases hz with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (hsup z h1)
      · intro z hz; simp at hz ⊢; rcases hz with h1 | h1
        · exact Or.inr (Or.inl h1)
        · rcases hsub z h1 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inr h2)

@[spec] theorem bTreeSet_new_spec (T : Type) :
    ⦃ ⌜ True ⌝ ⦄ alloc.collections.btree.set.BTreeSetTGlobal.new T
    ⦃ ⇓ s => ⌜ s.elems = [] ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

/-- `insert`: total; keeps every element, adds at most `x`. -/
@[spec] theorem bTreeSet_insert_spec (ac : core.alloc.AllocatorClone A) (O : core.cmp.Ord T)
    (s : alloc.collections.btree.set.BTreeSet T A) (x : T) :
    ⦃ ⌜ OrdTotal O ⌝ ⦄ alloc.collections.btree.set.BTreeSet.insert ac O s x
    ⦃ ⇓ r => ⌜ r.2.elems.length ≤ s.elems.length + 1 ∧ (∀ z ∈ s.elems, z ∈ r.2.elems) ∧
        ∀ z ∈ r.2.elems, z = x ∨ z ∈ s.elems ⌝ ⦄ := by
  apply RustM.triple_of_pre
  intro ho
  apply triple_of_ok_exists
  unfold alloc.collections.btree.set.BTreeSet.insert
  obtain ⟨b, l', hl, h1, h2, h3⟩ := sortedInsert_total (cmp := O.cmp) ho x s.elems
  exact ⟨(b, ⟨l'⟩), by simp [hl], h1, h2, h3⟩

theorem bTreeSet_contains_pure {Q : Type} (ac : core.alloc.AllocatorClone A)
    (B : core.borrow.Borrow T Q) (O : core.cmp.Ord T) (OQ : core.cmp.Ord Q)
    {g : T → Q} {c : Q → Q → core.cmp.Ordering} (hb : BorrowBy B g) (hc : OrdBy OQ c)
    (s : alloc.collections.btree.set.BTreeSet T A) (x : Q) :
    alloc.collections.btree.set.BTreeSet.contains ac B O OQ s x
      = ok (s.elems.any fun y => ordIsEq (c (g y) x)) := by
  unfold alloc.collections.btree.set.BTreeSet.contains
  exact sortedMem_pure (c := fun y x => c (g y) x) (fun y => by simp only [hb y, bind_ok, hc (g y) x]) _

@[spec] theorem bTreeSet_contains_spec {Q : Type} (ac : core.alloc.AllocatorClone A)
    (B : core.borrow.Borrow T Q) (O : core.cmp.Ord T) (OQ : core.cmp.Ord Q)
    (s : alloc.collections.btree.set.BTreeSet T A) (x : Q) :
    ⦃ ⌜ BorrowTotal B ∧ OrdTotal OQ ⌝ ⦄ alloc.collections.btree.set.BTreeSet.contains ac B O OQ s x
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  apply RustM.triple_of_pre
  rintro ⟨hb, ho⟩
  apply triple_of_ok_exists
  unfold alloc.collections.btree.set.BTreeSet.contains
  obtain ⟨r, hr⟩ := sortedMem_total (cmp := fun y x => do
      let y' ← B.borrow y
      OQ.cmp y' x) (x := x) (fun y => by
    obtain ⟨b, hb'⟩ := hb y
    obtain ⟨r, hr⟩ := ho b x
    exact ⟨r, by simp only [hb', bind_ok, hr]⟩) s.elems
  exact ⟨r, hr, trivial⟩

/-- `contains` after `insert` (identity borrow; `cmp` reflexive and symmetric on `Equal`). -/
theorem bTreeSet_contains_insert (ac : core.alloc.AllocatorClone A) (O : core.cmp.Ord T)
    {c : T → T → core.cmp.Ordering} (hc : OrdBy O c) (hrefl : ∀ x, c x x = .Equal)
    (hsym : ∀ a b, c a b = .Equal → c b a = .Equal)
    (s s' : alloc.collections.btree.set.BTreeSet T A) (x : T) (b : Bool)
    (h : alloc.collections.btree.set.BTreeSet.insert ac O s x = ok (b, s')) :
    alloc.collections.btree.set.BTreeSet.contains ac (core.borrow.Borrow.Blanket T) O O s' x
      = ok true := by
  unfold alloc.collections.btree.set.BTreeSet.insert at h
  rw [sortedInsert_pure hc] at h
  simp only [bind_ok] at h
  have h2 : ok ((sortedInsertPure c x s.elems).1,
      (⟨(sortedInsertPure c x s.elems).2⟩ : alloc.collections.btree.set.BTreeSet T A))
      = ok (b, s') := h
  simp only [ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  rw [bTreeSet_contains_pure ac (core.borrow.Borrow.Blanket T) O O (g := id) (c := c)
    (fun x => rfl) hc]
  -- some element of the inserted list is `Equal` to `x`
  have key : ∀ l : List T, ∃ y ∈ (sortedInsertPure c x l).2, c x y = .Equal := by
    intro l
    induction l with
    | nil => exact ⟨x, by simp [sortedInsertPure], hrefl x⟩
    | cons y ys ih =>
      simp only [sortedInsertPure]
      cases hxy : c x y
      · exact ⟨x, by simp, hrefl x⟩
      · exact ⟨y, by simp, hxy⟩
      · obtain ⟨z, hz, hcz⟩ := ih
        exact ⟨z, by simp [hz], hcz⟩
  obtain ⟨y, hy, hcy⟩ := key s.elems
  simp only [ok.injEq]
  rw [List.any_eq_true]
  exact ⟨y, hy, by simp [ordIsEq, hsym _ _ hcy]⟩

end BTreeSet

/-! ## `Peekable` -/

section Peekable
variable {I Item : Type}

/-- `Option` of the model's `peek` result for an item yielded by `next`. -/
def peekOf : core.option.Option Item → Option Item
  | core.option.Option.Some x => some x
  | core.option.Option.None => none

/-- `peekable` then `next` is the inner `next`. -/
theorem peekable_next_fresh (inst : core.iter.traits.iterator.Iterator I Item) (it : I) :
    (do let p ← core.iter.traits.iterator.Iterator.peekable inst it
        core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next inst p)
    = (do let (o, it') ← inst.next it; ok (o, (⟨it', none⟩ : core.iter.adapters.peekable.Peekable I Item))) := by
  simp [core.iter.traits.iterator.Iterator.peekable, core.iter.traits.iterator.Iterator.peekable.default,
    core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next]

/-- `peek` with nothing peeked calls the inner `next` and remembers its answer. -/
theorem peekable_peek_none (inst : core.iter.traits.iterator.Iterator I Item) (it : I)
    (p1 : core.iter.adapters.peekable.Peekable I Item) (o : Option Item)
    (h : core.iter.adapters.peekable.Peekable.peek inst ⟨it, none⟩ = ok (o, p1)) :
    ∃ c it', inst.next it = ok (c, it') ∧ o = peekOf c ∧ p1 = ⟨it', some (peekOf c)⟩ := by
  simp only [core.iter.adapters.peekable.Peekable.peek] at h
  obtain ⟨⟨c, it'⟩, hn, h⟩ := RustM.bind_eq_ok.1 h
  refine ⟨c, it', hn, ?_⟩
  have h2 : ok (peekOf c, (⟨it', some (peekOf c)⟩ : core.iter.adapters.peekable.Peekable I Item))
      = ok (o, p1) := h
  simp only [ok.injEq, Prod.mk.injEq] at h2
  exact ⟨h2.1.symm, h2.2.symm⟩

/-- `next` with nothing peeked is the inner `next`. -/
theorem peekable_next_none (inst : core.iter.traits.iterator.Iterator I Item) (it : I)
    (c : core.option.Option Item) (q : core.iter.adapters.peekable.Peekable I Item)
    (h : core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next inst
      ⟨it, none⟩ = ok (c, q)) :
    ∃ it', inst.next it = ok (c, it') ∧ q = ⟨it', none⟩ := by
  simp only [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next] at h
  obtain ⟨⟨c', it'⟩, hn, h⟩ := RustM.bind_eq_ok.1 h
  have h2 : ok (c', (⟨it', none⟩ : core.iter.adapters.peekable.Peekable I Item)) = ok (c, q) := h
  simp only [ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨it', hn, rfl⟩

/-- `peek` is idempotent. -/
theorem peekable_peek_peek (inst : core.iter.traits.iterator.Iterator I Item)
    (p p1 : core.iter.adapters.peekable.Peekable I Item) (o : Option Item)
    (h : core.iter.adapters.peekable.Peekable.peek inst p = ok (o, p1)) :
    core.iter.adapters.peekable.Peekable.peek inst p1 = ok (o, p1) := by
  obtain ⟨it, pk⟩ := p
  cases pk with
  | some q =>
    simp [core.iter.adapters.peekable.Peekable.peek] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [core.iter.adapters.peekable.Peekable.peek]
  | none =>
    obtain ⟨c, it', hn, rfl, rfl⟩ := peekable_peek_none inst it p1 o h
    simp [core.iter.adapters.peekable.Peekable.peek]

/-- `peek` then `next`: `next` returns what `peek` showed, and clears the peeked item. -/
theorem peekable_peek_next (inst : core.iter.traits.iterator.Iterator I Item)
    (p p1 : core.iter.adapters.peekable.Peekable I Item) (o : Option Item)
    (h : core.iter.adapters.peekable.Peekable.peek inst p = ok (o, p1)) :
    ∃ c, core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next inst p1
      = ok (c, ⟨p1.iter, none⟩) ∧ peekOf c = o := by
  obtain ⟨it, pk⟩ := p
  cases pk with
  | some q =>
    simp [core.iter.adapters.peekable.Peekable.peek] at h
    obtain ⟨rfl, rfl⟩ := h
    cases q <;> simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next,
      peekOf]
  | none =>
    obtain ⟨c, it', hn, rfl, rfl⟩ := peekable_peek_none inst it p1 o h
    cases c <;> simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next,
      peekOf]

/-- `next` after `peek` agrees with `next` on the original (the model state is the same). -/
theorem peekable_next_after_peek (inst : core.iter.traits.iterator.Iterator I Item)
    (p p1 q : core.iter.adapters.peekable.Peekable I Item) (o : Option Item)
    (c : core.option.Option Item)
    (h : core.iter.adapters.peekable.Peekable.peek inst p = ok (o, p1))
    (hn : core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next inst p
      = ok (c, q)) :
    core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next inst p1
      = ok (c, q) := by
  obtain ⟨it, pk⟩ := p
  cases pk with
  | some r =>
    simp [core.iter.adapters.peekable.Peekable.peek] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hn
  | none =>
    obtain ⟨c1, it', hn1, rfl, rfl⟩ := peekable_peek_none inst it p1 o h
    obtain ⟨it'', hn2, rfl⟩ := peekable_next_none inst it c q hn
    rw [hn1] at hn2
    simp only [ok.injEq, Prod.mk.injEq] at hn2
    obtain ⟨h1, h2⟩ := hn2
    subst h1; subst h2
    cases c1 <;> simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next,
      peekOf]

/-- A `Peekable` over `it` with nothing peeked yields what `it` yields. -/
theorem peekable_yields (inst : core.iter.traits.iterator.Iterator I Item) :
    ∀ (l : List Item) (it : I), Yields inst it l →
      Yields (core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator inst)
        (⟨it, none⟩ : core.iter.adapters.peekable.Peekable I Item) l
  | [], it, ⟨it', hn⟩ => ⟨⟨it', none⟩, by
      simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next, hn]⟩
  | x :: xs, it, ⟨it', hn, hy⟩ => ⟨⟨it', none⟩, by
      simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next, hn],
      peekable_yields inst xs it' hy⟩

/-- With an item peeked, the `Peekable` yields it first. -/
theorem peekable_peeked_yields (inst : core.iter.traits.iterator.Iterator I Item)
    (it : I) (x : Item) (l : List Item) (hy : Yields inst it l) :
    Yields (core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator inst)
      (⟨it, some (some x)⟩ : core.iter.adapters.peekable.Peekable I Item) (x :: l) :=
  ⟨⟨it, none⟩, by
    simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator,
      core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next],
    peekable_yields inst l it hy⟩

@[spec] theorem peekable_peekable_spec (inst : core.iter.traits.iterator.Iterator I Item) (it : I) :
    ⦃ ⌜ True ⌝ ⦄ core.iter.traits.iterator.Iterator.peekable inst it
    ⦃ ⇓ p => ⌜ p.iter = it ∧ p.peeked = none ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl, rfl⟩

@[spec] theorem peekable_peek_spec (inst : core.iter.traits.iterator.Iterator I Item)
    (p : core.iter.adapters.peekable.Peekable I Item) :
    ⦃ ⌜ IterTotal inst ⌝ ⦄ core.iter.adapters.peekable.Peekable.peek inst p
    ⦃ ⇓ r => ⌜ r.2.peeked = some r.1 ⌝ ⦄ := by
  apply RustM.triple_of_pre
  intro ht
  apply triple_of_ok_exists
  obtain ⟨it, pk⟩ := p
  cases pk with
  | some q => exact ⟨(q, ⟨it, some q⟩), by simp [core.iter.adapters.peekable.Peekable.peek], by simp⟩
  | none =>
    obtain ⟨⟨c, it'⟩, hn⟩ := ht it
    exact ⟨(peekOf c, ⟨it', some (peekOf c)⟩),
      by simp [core.iter.adapters.peekable.Peekable.peek, hn]; rfl, rfl⟩

@[spec] theorem peekable_next_spec (inst : core.iter.traits.iterator.Iterator I Item)
    (p : core.iter.adapters.peekable.Peekable I Item) :
    ⦃ ⌜ IterTotal inst ⌝ ⦄
    core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next inst p
    ⦃ ⇓ r => ⌜ r.2.peeked = none ⌝ ⦄ := by
  apply RustM.triple_of_pre
  intro ht
  apply triple_of_ok_exists
  obtain ⟨it, pk⟩ := p
  cases pk with
  | some q =>
    cases q with
    | none => exact ⟨(core.option.Option.None, ⟨it, none⟩), by simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next], by simp⟩
    | some v => exact ⟨(core.option.Option.Some v, ⟨it, none⟩), by simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next], by simp⟩
  | none =>
    obtain ⟨⟨c, it'⟩, hn⟩ := ht it
    exact ⟨(c, ⟨it', none⟩), by simp [core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next, hn], by simp⟩

end Peekable

/-! ## `cloned`, `copied`, `once` -/

section Adapters
variable {Self T Item : Type}

@[spec] theorem iter_cloned_default_spec (i1 : core.iter.traits.iterator.Iterator Self T)
    (c : core.clone.Clone T) (i2 : core.iter.traits.iterator.Iterator Self Item) (s : Self) :
    ⦃ ⌜ True ⌝ ⦄ core.iter.traits.iterator.Iterator.cloned.default i1 c i2 s
    ⦃ ⇓ r => ⌜ r.iter = s ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

@[spec] theorem iter_copied_default_spec (i1 : core.iter.traits.iterator.Iterator Self T)
    (c : core.marker.Copy T) (i2 : core.iter.traits.iterator.Iterator Self Item) (s : Self) :
    ⦃ ⌜ True ⌝ ⦄ core.iter.traits.iterator.Iterator.copied.default i1 c i2 s
    ⦃ ⇓ r => ⌜ r.iter = s ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

/-- `Cloned` over an iterator that yields `l`, with a pure `clone` (`clone x = ok (g x)`), yields
`l.map g`. -/
theorem cloned_yields (i : core.iter.traits.iterator.Iterator Self T) (c : core.clone.Clone T)
    (g : T → T) (hc : ∀ x, c.clone x = ok (g x)) :
    ∀ (l : List T) (it : Self), Yields i it l →
      Yields (core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator i c)
        (⟨it⟩ : core.iter.adapters.cloned.Cloned Self) (l.map g)
  | [], it, ⟨it', hn⟩ => ⟨⟨it'⟩, by
      simp [core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator.next, hn]⟩
  | x :: xs, it, ⟨it', hn, hy⟩ => ⟨⟨it'⟩, by
      simp [core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator.next, hn, hc],
      cloned_yields i c g hc xs it' hy⟩

theorem copied_yields (i : core.iter.traits.iterator.Iterator Self T) (c : core.marker.Copy T) :
    ∀ (l : List T) (it : Self), Yields i it l →
      Yields (core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator i c)
        (⟨it⟩ : core.iter.adapters.copied.Copied Self) l
  | [], it, ⟨it', hn⟩ => ⟨⟨it'⟩, by
      simp [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next, hn]⟩
  | x :: xs, it, ⟨it', hn, hy⟩ => ⟨⟨it'⟩, by
      simp [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next, hn],
      copied_yields i c xs it' hy⟩

@[spec] theorem iter_once_spec (x : T) :
    ⦃ ⌜ True ⌝ ⦄ core.iter.sources.once.once x ⦃ ⇓ r => ⌜ r.val = core.option.Option.Some x ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, rfl⟩

theorem once_yields (x : T) :
    Yields (core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator T)
      (⟨core.option.Option.Some x⟩ : core.iter.sources.once.Once T) [x] :=
  ⟨⟨core.option.Option.None⟩, rfl, ⟨_, rfl⟩⟩

theorem mapM_clone_total (c : core.clone.Clone T) (hc : ∀ x, ∃ y, c.clone x = ok y) :
    ∀ l : List T, ∃ r, l.mapM c.clone = ok r ∧ r.length = l.length
  | [] => ⟨[], rfl, rfl⟩
  | x :: xs => by
    obtain ⟨y, hy⟩ := hc x
    obtain ⟨r, hr, hl⟩ := mapM_clone_total c hc xs
    exact ⟨y :: r, by simp [hy, hr, Functor.map], by simp [hl]⟩

/-- `Vec::from(&[T])`: total when `clone` is, and keeps the length. -/
theorem vec_from_slice_ok (c : core.clone.Clone T) (s : Slice T)
    (hc : ∀ x, ∃ y, c.clone x = ok y) :
    ∃ v, alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from c s = ok v ∧
      v.val.length = s.val.length := by
  obtain ⟨r, hr, hl⟩ := mapM_clone_total c hc s.val
  have hb : r.length ≤ Usize.max := by rw [hl]; exact Slice.length_ineq s
  unfold alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from alloc.slice.Dummy.to_vec
  have hs : (Slice.new T).val = [] := rfl
  simp [rust_primitives.sequence.seq_empty, rust_primitives.sequence.seq_extend, hr,
    alloc.vec.from_seq]
  have hlt : 0 + r.length ≤ Usize.max := by simpa using hb
  exact ⟨_, dite_eq_left_of_eq_true (eq_true hlt), by simp [Slice.from_val, hl]⟩

@[spec] theorem vec_from_slice_spec (c : core.clone.Clone T) (s : Slice T) :
    ⦃ ⌜ ∀ x, ∃ y, c.clone x = ok y ⌝ ⦄ alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from c s
    ⦃ ⇓ v => ⌜ v.val.length = s.val.length ⌝ ⦄ := by
  apply RustM.triple_of_pre
  intro hc
  exact triple_of_ok_exists (vec_from_slice_ok c s hc)

end Adapters

/-! ## `to_string` -/

@[spec] theorem toString_spec {T : Type} (d : core.fmt.Display T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.string.ToString.Blanket.to_string d x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_of_ok_exists ⟨_, rfl, trivial⟩

end openmls
