/- Missing std models for the openmls-full extraction: `core` / `alloc` / `std`
items that the extraction reaches and that neither CoreModels (hax-lean v0.3.34)
nor TlsCodec's `Assumptions/MissingCoreModels.lean` provide.

Hand-written. Executable models (`def`) where the std behaviour is simple
enough to state, with the deviations from std noted; `axiom` otherwise (each
one is an assumption of every proof using it: check with `#print axioms`).
Crate-independent: imports only Aeneas, CoreModels and TlsCodec's core models.
Candidates for moving to TlsCodec's `MissingCoreModels.lean` / hax's core
models. -/
module

public import Aeneas
public import CoreModels
public import TlsCodec.Extraction
public import TlsCodec.Assumptions.MissingCoreModels
@[expose] public section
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
-- Stubs print their name on every call (the compiler would cache the closed term)
set_option compiler.extract_closed false

namespace CoreModels

/-! ## Stubs of opaque functions

The generated `Deps.lean` / `FunsExternal.lean` declare the functions they have
no body for as `opaque … := Stub.stub "<name>"` (scripts/opaque_axioms.py).
Logically an `opaque` is as unknown as an `axiom`, but it compiles, so its
callers stay executable (test-vector harness). At runtime a stub prints its
name on stderr and fails (`panic`). -/

/-- Runtime stand-in for an opaque function, from its name. -/
class Stub (α : Sort u) where
  stub : String → α

instance {α : Type u} : Stub (RustM α) where
  stub n := dbgTrace s!"[stub] {n} called" fun _ => RustM.fail .panic

instance {α : Sort u} {β : α → Sort v} [∀ a, Stub (β a)] : Stub ((a : α) → β a) where
  stub n := fun _ => Stub.stub n


/-! ## `Hash` -/

/-- Trait implementation: [alloc::vec::{impl core::hash::Hash for Vec<T>}], on TlsCodec's
    `hash` (axiom). Here because the generated `Deps.lean` would take it from the
    run without core models, whose impl has an extra allocator type parameter. -/
@[reducible]
def alloc.vec.Vec.Insts.CoreHashHash {T : Type _} (HashInst : core.hash.Hash T) :
    core.hash.Hash (alloc.vec.Vec T) := {
  hash := fun {H : Type} (HasherInst : core.hash.Hasher H) =>
    alloc.vec.Vec.Insts.CoreHashHash.hash HashInst HasherInst
}

/-! ## Iterator adapters / sources and their `Iterator` impls

Aeneas emits these trait impls as `impl_def` (with provided-method fields that
CoreModels' `Iterator` does not have), which `gen_deps.py` does not pick up: they
are modelled here, together with the (opaque or simple) types they are about.
References `&T` are erased by aeneas, so `Iterator<Item = &T>` has item `T`. -/

open core.option in
/-- [core::iter::adapters::cloned::Cloned]: wraps the inner iterator. -/
structure core.iter.adapters.cloned.Cloned (I : Type _) : Type where
  iter : I

/-- [core::iter::adapters::cloned::{impl Iterator for Cloned<I>}::next]: `inner.next()` then
    `Clone::clone` of the item. -/
def core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator.next
    {I T : Type _} (IterInst : core.iter.traits.iterator.Iterator I T)
    (CloneInst : core.clone.Clone T) (self : core.iter.adapters.cloned.Cloned I) :
    RustM ((core.option.Option T) × (core.iter.adapters.cloned.Cloned I)) := do
  let (o, it) ← IterInst.next self.iter
  match o with
  | core.option.Option.Some x =>
    let y ← CloneInst.clone x
    ok (core.option.Option.Some y, ⟨it⟩)
  | core.option.Option.None => ok (core.option.Option.None, ⟨it⟩)

/-- Trait implementation: [core::iter::adapters::cloned::{impl Iterator for Cloned<I>}] -/
@[reducible]
def core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator
    {I T : Type _} (IterInst : core.iter.traits.iterator.Iterator I T)
    (CloneInst : core.clone.Clone T) :
    core.iter.traits.iterator.Iterator (core.iter.adapters.cloned.Cloned I) T := {
  next := core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator.next
    IterInst CloneInst
}

/-- [core::iter::adapters::copied::Copied]: wraps the inner iterator. -/
structure core.iter.adapters.copied.Copied (I : Type _) : Type where
  iter : I

/-- [core::iter::adapters::copied::{impl Iterator for Copied<I>}::next]: `inner.next()`
    (a `Copy` copy is bitwise, `CopyInst` is unused). -/
def core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next
    {I T : Type _} (IterInst : core.iter.traits.iterator.Iterator I T)
    (CopyInst : core.marker.Copy T) (self : core.iter.adapters.copied.Copied I) :
    RustM ((core.option.Option T) × (core.iter.adapters.copied.Copied I)) := do
  let (o, it) ← IterInst.next self.iter
  ok (o, ⟨it⟩)

/-- Trait implementation: [core::iter::adapters::copied::{impl Iterator for Copied<I>}] -/
@[reducible]
def core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator
    {I T : Type _} (IterInst : core.iter.traits.iterator.Iterator I T)
    (CopyInst : core.marker.Copy T) :
    core.iter.traits.iterator.Iterator (core.iter.adapters.copied.Copied I) T := {
  next := core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next
    IterInst CopyInst
}

/-- [core::iter::sources::once::Once]: the pending item. -/
structure core.iter.sources.once.Once (T : Type _) : Type where
  val : core.option.Option T

/-- [core::iter::sources::once::{impl Iterator for Once<T>}::next]. -/
def core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type _} (self : core.iter.sources.once.Once T) :
    RustM ((core.option.Option T) × (core.iter.sources.once.Once T)) :=
  ok (self.val, ⟨core.option.Option.None⟩)

/-- Trait implementation: [core::iter::sources::once::{impl Iterator for Once<T>}] -/
@[reducible]
def core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator (T : Type _) :
    core.iter.traits.iterator.Iterator (core.iter.sources.once.Once T) T := {
  next := core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next
}

/-- [core::iter::sources::repeat_with::RepeatWith]: the generator closure. -/
structure core.iter.sources.repeat_with.RepeatWith (F : Type _) : Type where
  f : F

/-- [core::iter::sources::repeat_with::{impl Iterator for RepeatWith<F>}::next]: always
    `Some (f ())`. -/
def core.iter.sources.repeat_with.RepeatWith.Insts.CoreIterTraitsIteratorIterator.next
    {A F : Type _} (FnMutInst : core.ops.function.FnMut F Unit A)
    (self : core.iter.sources.repeat_with.RepeatWith F) :
    RustM ((core.option.Option A) × (core.iter.sources.repeat_with.RepeatWith F)) := do
  let (a, f) ← FnMutInst.call_mut self.f ()
  ok (core.option.Option.Some a, ⟨f⟩)

/-- Trait implementation: [core::iter::sources::repeat_with::{impl Iterator for RepeatWith<F>}] -/
@[reducible]
def core.iter.sources.repeat_with.RepeatWith.Insts.CoreIterTraitsIteratorIterator
    {A F : Type _} (FnMutInst : core.ops.function.FnMut F Unit A) :
    core.iter.traits.iterator.Iterator (core.iter.sources.repeat_with.RepeatWith F) A := {
  next := core.iter.sources.repeat_with.RepeatWith.Insts.CoreIterTraitsIteratorIterator.next
    FnMutInst
}

/-- [core::option::IntoIter]: the pending item. -/
structure core.option.IntoIter (A : Type _) : Type where
  val : core.option.Option A

/-- [core::option::{impl Iterator for IntoIter<A>}::next]. -/
def core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {A : Type _}
    (self : core.option.IntoIter A) :
    RustM ((core.option.Option A) × (core.option.IntoIter A)) :=
  ok (self.val, ⟨core.option.Option.None⟩)

/-- Trait implementation: [core::option::{impl Iterator for IntoIter<A>}] -/
@[reducible]
def core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator (A : Type _) :
    core.iter.traits.iterator.Iterator (core.option.IntoIter A) A := {
  next := core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
}

/-- [core::option::Iter] (`Option::iter`; `&A` erased): the pending item. -/
structure core.option.Iter (A : Type _) : Type where
  val : core.option.Option A

/-- [core::option::{impl Iterator for Iter<'a, A>}::next]. -/
def core.option.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAA.next {A : Type _}
    (self : core.option.Iter A) :
    RustM ((core.option.Option A) × (core.option.Iter A)) :=
  ok (self.val, ⟨core.option.Option.None⟩)

/-- Trait implementation: [core::option::{impl Iterator for Iter<'a, A>}] -/
@[reducible]
def core.option.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAA (A : Type _) :
    core.iter.traits.iterator.Iterator (core.option.Iter A) A := {
  next := core.option.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAA.next
}

/-- [core::option::{impl IntoIterator for &Option<T>}::into_iter]. -/
def core.SharedAOption.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
    {T : Type _} (self : core.option.Option T) : RustM (core.option.Iter T) :=
  ok ⟨self⟩

/-- Trait implementation: [core::option::{impl IntoIterator for &Option<T>}] -/
@[reducible]
def core.SharedAOption.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter (T : Type _) :
    core.iter.traits.collect.IntoIterator (core.option.Option T) T (core.option.Iter T) := {
  iteratorIteratorInst := core.option.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAA T
  into_iter := core.SharedAOption.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
}

/-- [core::iter::adapters::peekable::Peekable]: the inner iterator and the peeked item
    (`None`: nothing peeked yet; `Some None`: the inner iterator was found exhausted). Executable
    model of std's `Peekable`. -/
structure core.iter.adapters.peekable.Peekable (I : Type _) (Clause0_Item : Type _) where
  iter : I
  peeked : Option (Option Clause0_Item)

/-- [core::iter::adapters::peekable::{impl Iterator for Peekable<I>}::next]: the peeked item if
    any (then clear it), else the inner `next`. -/
def core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next
    {I Clause0_Item : Type _} (IterInst : core.iter.traits.iterator.Iterator I Clause0_Item)
    (self : core.iter.adapters.peekable.Peekable I Clause0_Item) :
    RustM ((core.option.Option Clause0_Item) × (core.iter.adapters.peekable.Peekable I Clause0_Item)) :=
  match self.peeked with
  | some (some x) => ok (core.option.Option.Some x, ⟨self.iter, none⟩)
  | some none => ok (core.option.Option.None, ⟨self.iter, none⟩)
  | none => do
    let (o, it) ← IterInst.next self.iter
    ok (o, ⟨it, none⟩)

/-- [core::iter::adapters::peekable::{Peekable<I, Clause0_Item>}::peek]: the next item without
    consuming it (it is fetched from the inner iterator once, then remembered). -/
def core.iter.adapters.peekable.Peekable.peek
    {I Clause0_Item : Type _} (IterInst : core.iter.traits.iterator.Iterator I Clause0_Item)
    (self : core.iter.adapters.peekable.Peekable I Clause0_Item) :
    RustM ((Option Clause0_Item) × (core.iter.adapters.peekable.Peekable I Clause0_Item)) :=
  match self.peeked with
  | some p => ok (p, self)
  | none => do
    let (o, it) ← IterInst.next self.iter
    let p : Option Clause0_Item := match o with
      | core.option.Option.Some x => some x
      | core.option.Option.None => none
    ok (p, ⟨it, some p⟩)

/-- Trait implementation: [core::iter::adapters::peekable::{impl Iterator for Peekable<I>}] -/
@[reducible]
def core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator
    {I Clause0_Item : Type _} (IterInst : core.iter.traits.iterator.Iterator I Clause0_Item) :
    core.iter.traits.iterator.Iterator (core.iter.adapters.peekable.Peekable I Clause0_Item)
      Clause0_Item := {
  next := core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next IterInst
}

/-- [std::collections::hash::set::Iter]. ASSUMED opaque. -/
axiom std.collections.hash.set.Iter (K : Type _) : Type

/-- [std::collections::hash::set::{impl Iterator for Iter<'a, K>}::next]. ASSUMED. -/
opaque std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK.next
    {K : Type _} : std.collections.hash.set.Iter K →
    RustM ((core.option.Option K) × (std.collections.hash.set.Iter K)) :=
  Stub.stub "std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK.next"

/-- Trait implementation: [std::collections::hash::set::{impl Iterator for Iter<'a, K>}] -/
@[reducible]
def std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK
    (K : Type _) : core.iter.traits.iterator.Iterator (std.collections.hash.set.Iter K) K := {
  next := std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK.next
}

/-- [alloc::collections::btree::map::BTreeMap]: the entries, sorted by key (by the `Ord`
    instance's `cmp`), without duplicate keys. Executable model. -/
structure alloc.collections.btree.map.BTreeMap (K : Type _) (V : Type _) (A : Type _) where
  entries : List (K × V)

/-- [alloc::collections::btree::map::{BTreeMap<K, V, Global>}::new] -/
def alloc.collections.btree.map.BTreeMapKVGlobal.new (K : Type _) (V : Type _) :
    RustM (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) :=
  ok ⟨[]⟩

/-- [alloc::collections::btree::map::Iter]: the remaining entries, in key order. -/
structure alloc.collections.btree.map.Iter (K : Type _) (V : Type _) where
  items : List (K × V)

/-- [alloc::collections::btree::map::{impl Iterator for Iter<'a, K, V>}::next]: pops the first
    remaining entry. -/
def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
    {K V : Type _} (self : alloc.collections.btree.map.Iter K V) :
    RustM ((core.option.Option (K × V)) × (alloc.collections.btree.map.Iter K V)) :=
  match self.items with
  | [] => ok (core.option.Option.None, self)
  | x :: xs => ok (core.option.Option.Some x, ⟨xs⟩)

/-- Trait implementation: [alloc::collections::btree::map::{impl Iterator for Iter<'a, K, V>}] -/
@[reducible]
def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
    (K V : Type _) :
    core.iter.traits.iterator.Iterator (alloc.collections.btree.map.Iter K V) (K × V) := {
  next := alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
}

/-- [alloc::collections::vec_deque::iter::Iter]. ASSUMED opaque. -/
axiom alloc.collections.vec_deque.iter.Iter (T : Type _) : Type

/-- [alloc::collections::vec_deque::iter::{impl Iterator for Iter<'a, T>}::next]. ASSUMED. -/
opaque alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
    {T : Type _} : alloc.collections.vec_deque.iter.Iter T →
    RustM ((core.option.Option T) × (alloc.collections.vec_deque.iter.Iter T)) :=
  Stub.stub "alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next"

/-- Trait implementation: [alloc::collections::vec_deque::iter::{impl Iterator for Iter<'a, T>}] -/
@[reducible]
def alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
    (T : Type _) :
    core.iter.traits.iterator.Iterator (alloc.collections.vec_deque.iter.Iter T) T := {
  next := alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
}

/-- [alloc::collections::vec_deque::iter::{impl DoubleEndedIterator for Iter<'a, T>}::next_back]. ASSUMED. -/
opaque alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
    {T : Type _} : alloc.collections.vec_deque.iter.Iter T →
    RustM ((core.option.Option T) × (alloc.collections.vec_deque.iter.Iter T)) :=
  Stub.stub "alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back"

/-- Trait implementation: [alloc::collections::vec_deque::iter::{impl DoubleEndedIterator for Iter}] -/
@[reducible]
def alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
    (T : Type _) :
    core.iter.traits.double_ended.DoubleEndedIterator (alloc.collections.vec_deque.iter.Iter T) T := {
  iteratorIteratorInst :=
    alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T
  next_back :=
    alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
}

/-- [alloc::collections::vec_deque::into_iter::{impl DoubleEndedIterator for IntoIter<T, A>}::next_back]:
    removes and returns the last element. -/
def alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back
    {T A : Type _} (self : alloc.collections.vec_deque.into_iter.IntoIter T A) :
    RustM ((core.option.Option T) × (alloc.collections.vec_deque.into_iter.IntoIter T A)) := do
  let (s, pd) := self
  let i ← rust_primitives.sequence.seq_len s
  if i = 0#usize
  then ok (core.option.Option.None, self)
  else
    let j ← i - 1#usize
    let (t, s1) ← rust_primitives.sequence.seq_remove s j
    ok (core.option.Option.Some t, (s1, pd))

/-- Trait implementation: [alloc::collections::vec_deque::into_iter::{impl DoubleEndedIterator for IntoIter<T, A>}] -/
@[reducible]
def alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator
    (T A : Type _) :
    core.iter.traits.double_ended.DoubleEndedIterator
      (alloc.collections.vec_deque.into_iter.IntoIter T A) T := {
  iteratorIteratorInst :=
    alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T A
  next_back :=
    alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back
}

/-! ## Reference / blanket impls (`&T` is erased to `T` by aeneas) and small items -/

/-- [core::cmp::{impl Eq for &A}] -/
@[reducible]
def core.Shared0A.Insts.CoreCmpEq {A : Type _} (EqInst : core.cmp.Eq A) : core.cmp.Eq A := EqInst

/-- [core::hash::{impl Hash for &T}] -/
@[reducible]
def core.Shared0T.Insts.CoreHashHash {T : Type _} (HashInst : core.hash.Hash T) :
    core.hash.Hash T := HashInst

/-- [core::borrow::{impl Borrow<T> for &T}] -/
@[reducible]
def core.Shared0T.Insts.CoreBorrowBorrow (T : Type _) : core.borrow.Borrow T T := {
  borrow := fun x => ok x
}

/-- [core::fmt::{impl Display for &T}] -/
@[reducible]
def core.Shared0T.Insts.CoreFmtDisplay {T : Type _} (DisplayInst : core.fmt.Display T) :
    core.fmt.Display T := DisplayInst

/-- [core::fmt::{impl Display for !}]: `!` has no value. -/
@[reducible]
def core.Never.Insts.CoreFmtDisplay : core.fmt.Display Never := {
  fmt := fun x _ => nomatch x
}

/-- [core::fmt::{impl Display for str}]. DEVIATION(std): the text is not modelled (the
    `Formatter` is `Unit`): writing succeeds and writes nothing. -/
@[reducible]
def core.Str.Insts.CoreFmtDisplay : core.fmt.Display Str := {
  fmt := fun _ f => ok (core.result.Result.Ok (), f)
}

/-- [core::cmp::Ord::min] at `u32`: the smaller of the two. -/
def core.U32.Insts.CoreCmpOrd.min (a b : Std.U32) : RustM Std.U32 :=
  ok (if a.val ≤ b.val then a else b)

/-- [core::cmp::Ord::min] at `usize`: the smaller of the two. -/
def core.Usize.Insts.CoreCmpOrd.min (a b : Std.Usize) : RustM Std.Usize :=
  ok (if a.val ≤ b.val then a else b)

/-- [alloc::slice::{impl ToOwned for [T]}::to_owned]: clone each element. -/
def alloc.Slice.Insts.AllocBorrowToOwnedVec.to_owned {T : Type _}
    (CloneInst : core.clone.Clone T) (s : Slice T) : RustM (alloc.vec.Vec T) := do
  alloc.slice.Dummy.to_vec CloneInst s

/-- Builtin `Clone` clause (builtin types, e.g. tuples) on CoreModels' `Clone`: the identity.
    With `-core-models-lib`, aeneas refers to it as `core.clone.BuiltinClone` (Aeneas'
    own `BuiltinClone` is a `Std.core.clone.Clone`). -/
@[reducible]
def core.clone.BuiltinClone (Self : Type _) : core.clone.Clone Self := {
  clone := fun x => ok x
  clone_from := fun _ x => ok x
}

/-- Builtin `Copy` clause on CoreModels' `Copy` (see `core.clone.BuiltinClone`). -/
@[reducible]
def core.marker.BuiltinCopy (Self : Type _) : core.marker.Copy Self := {
  cloneCloneInst := core.clone.BuiltinClone Self
}

/-- [std::hash::random::RandomState]: the hasher seed. Model: no state (the
    `HashSet` model below compares elements, it does not hash them). -/
structure std.hash.random.RandomState where

/-- [std::hash::random::{impl Default for RandomState}::default] -/
def std.hash.random.RandomState.Insts.CoreDefaultDefault.default :
    RustM std.hash.random.RandomState :=
  ok {}

/-- Trait implementation: [core::clone::{impl Clone for RandomState}]: a bitwise copy. -/
@[reducible]
def std.hash.random.RandomState.Insts.CoreCloneClone :
    core.clone.Clone std.hash.random.RandomState := {
  clone := fun x => ok x
  clone_from := fun _ x => ok x
}

/-! ## Time and clock

Trust base T4: the only assumption about the clock is that `SystemTime::now` returns some
value (`SystemTime.clock`, an `opaque` constant) and never fails. `Duration` and `SystemTime`
are exact integers (nanoseconds), so the arithmetic below never overflows (std's `Duration` is
bounded by `u64::MAX` seconds, which `as_secs` truncates to). DEVIATION(std): the runtime clock
value is the epoch (`opaque` constants are compiled to their `Inhabited` default). -/

/-- [core::time::Duration]: a number of nanoseconds. -/
structure core.time.Duration where
  nanos : Nat

/-- The `Ordering` of two naturals (`PartialOrd` of `Duration`, `SystemTime`). -/
def natOrdering (a b : Nat) : core.cmp.Ordering :=
  if a < b then core.cmp.Ordering.Less else if a = b then core.cmp.Ordering.Equal
  else core.cmp.Ordering.Greater

/-- Trait implementation: [core::cmp::{impl PartialOrd for Duration}]: order of the lengths. -/
@[reducible]
def core.time.Duration.Insts.CoreCmpPartialOrdDuration :
    core.cmp.PartialOrd core.time.Duration core.time.Duration := {
  PartialEqInst := {
    eq := fun a b => ok (decide (a.nanos = b.nanos))
    ne := fun a b => ok (decide (a.nanos ≠ b.nanos))
  }
  partial_cmp := fun a b => ok (some (natOrdering a.nanos b.nanos))
  lt := fun a b => ok (decide (a.nanos < b.nanos))
  le := fun a b => ok (decide (a.nanos ≤ b.nanos))
  gt := fun a b => ok (decide (a.nanos > b.nanos))
  ge := fun a b => ok (decide (a.nanos ≥ b.nanos))
}

/-- [core::time::{Duration}::as_secs]: whole seconds (std: at most `u64::MAX`, so the
    truncation modulo `2^64` of this model never occurs for a std `Duration`). -/
@[rust_fun "core::time::{core::time::Duration}::as_secs"]
def core.time.Duration.as_secs (d : core.time.Duration) : RustM Std.U64 :=
  ok ⟨BitVec.ofNat 64 (d.nanos / 1000000000)⟩

/-- [std::time::SystemTime]: nanoseconds since the Unix epoch (negative: before it). -/
structure std.time.SystemTime where
  nanos : Int

instance : Inhabited std.time.SystemTime := ⟨⟨0⟩⟩

/-- Trait implementation: [core::cmp::{impl PartialOrd for SystemTime}]: order of the instants. -/
@[reducible]
def std.time.SystemTime.Insts.CoreCmpPartialOrdSystemTime :
    core.cmp.PartialOrd std.time.SystemTime std.time.SystemTime := {
  PartialEqInst := {
    eq := fun a b => ok (decide (a.nanos = b.nanos))
    ne := fun a b => ok (decide (a.nanos ≠ b.nanos))
  }
  partial_cmp := fun a b => ok (some (if a.nanos < b.nanos then core.cmp.Ordering.Less
    else if a.nanos = b.nanos then core.cmp.Ordering.Equal else core.cmp.Ordering.Greater))
  lt := fun a b => ok (decide (a.nanos < b.nanos))
  le := fun a b => ok (decide (a.nanos ≤ b.nanos))
  gt := fun a b => ok (decide (a.nanos > b.nanos))
  ge := fun a b => ok (decide (a.nanos ≥ b.nanos))
}

/-- [std::time::SystemTimeError]: how far the argument of `duration_since` was ahead. -/
structure std.time.SystemTimeError where
  dur : core.time.Duration

/-- TRUST BASE T4: the wall clock. Any value would do; `now` never fails. -/
opaque std.time.SystemTime.clock : std.time.SystemTime

/-- [std::time::{SystemTime}::now]: the (opaque) clock value. -/
@[rust_fun "std::time::{std::time::SystemTime}::now"]
def std.time.SystemTime.now : RustM std.time.SystemTime := ok std.time.SystemTime.clock

/-- [std::time::UNIX_EPOCH]: instant 0. -/
@[rust_const "std::time::UNIX_EPOCH"]
def std.time.UNIX_EPOCH : RustM std.time.SystemTime := ok ⟨0⟩

/-- [std::time::{SystemTime}::duration_since]: `Ok (self - earlier)` if `earlier <= self`,
    else `Err` (carrying the difference). -/
@[rust_fun "std::time::{std::time::SystemTime}::duration_since"]
def std.time.SystemTime.duration_since (self earlier : std.time.SystemTime) :
    RustM (core.result.Result core.time.Duration std.time.SystemTimeError) :=
  if earlier.nanos ≤ self.nanos
  then ok (core.result.Result.Ok ⟨(self.nanos - earlier.nanos).toNat⟩)
  else ok (core.result.Result.Err ⟨⟨(earlier.nanos - self.nanos).toNat⟩⟩)

/-! ## Atomics (types; `new` / `load` are in `DepsModels.lean`, they take `Ordering`) -/

/-- [core::sync::atomic::private::Align1]: alignment marker, no content. -/
structure core.sync.atomic.private.Align1 (T : Type _) where

/-- [core::sync::atomic::Atomic]: the value (single-threaded model). -/
structure core.sync.atomic.Atomic (T : Type _) (Clause0_Storage : Type _) where
  val : T

/-! ## `HashMap`

Model: the entries in insertion order, without duplicate keys (by the `Eq` instance).
Rust's iteration order is unspecified. Lookup is linear. Methods: `DepsModels.lean`. -/

/-- [std::collections::hash::map::HashMap] -/
structure std.collections.hash.map.HashMap (K : Type _) (V : Type _) (S : Type _) (A : Type _) where
  entries : List (K × V)

/-- [std::collections::hash::map::{HashMap<K, V, RandomState, Global>}::new] -/
def std.collections.hash.map.HashMapKVRandomStateGlobal.new (K : Type _) (V : Type _) :
    RustM (std.collections.hash.map.HashMap K V std.hash.random.RandomState alloc.alloc.Global) :=
  ok ⟨[]⟩

/-- [std::collections::hash::map::{impl Default for HashMap<K, V, S, Global>}::default] -/
def std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    (K : Type _) (V : Type _) {S : Type _} (_ : core.default.Default S) :
    RustM (std.collections.hash.map.HashMap K V S alloc.alloc.Global) :=
  ok ⟨[]⟩

/-- [std::collections::hash::map::OccupiedEntry]: the map split around the entry
    (`before ++ kv :: after`). -/
structure std.collections.hash.map.OccupiedEntry (K : Type _) (V : Type _) (A : Type _) where
  before : List (K × V)
  kv : K × V
  after : List (K × V)

/-- [std::collections::hash::map::VacantEntry]: the map, the missing key, and the value
    inserted through the entry so far (if any). -/
structure std.collections.hash.map.VacantEntry (K : Type _) (V : Type _) (A : Type _) where
  entries : List (K × V)
  key : K
  val : Option V

/-- [std::collections::hash::map::{VacantEntry<'a, K, V, A>}::insert]: stores the value; returns
    it (as the `&mut V`) with the function that gives the entry back after the caller
    changed it. -/
def std.collections.hash.map.VacantEntry.insert {K V A : Type _}
    (self : std.collections.hash.map.VacantEntry K V A) (v : V) :
    RustM (V × (V → std.collections.hash.map.VacantEntry K V A)) :=
  ok (v, fun v' => { self with val := some v' })

/-- [std::collections::hash::map::{OccupiedEntry<'a, K, V, A>}::get] -/
def std.collections.hash.map.OccupiedEntry.get {K V A : Type _}
    (self : std.collections.hash.map.OccupiedEntry K V A) : RustM V :=
  ok self.kv.2

/-- [std::collections::hash::map::{OccupiedEntry<'a, K, V, A>}::insert]: replaces the value,
    returns the old one. -/
def std.collections.hash.map.OccupiedEntry.insert {K V A : Type _}
    (self : std.collections.hash.map.OccupiedEntry K V A) (v : V) :
    RustM (V × (std.collections.hash.map.OccupiedEntry K V A) ×
      (std.collections.hash.map.OccupiedEntry K V A → std.collections.hash.map.OccupiedEntry K V A)) :=
  ok (self.kv.2, { self with kv := (self.kv.1, v) }, fun e => e)

/-- [std::collections::hash::set::Intersection]: the elements left to yield. -/
structure std.collections.hash.set.Intersection (T : Type _) (S : Type _) (A : Type _) where
  items : List T

/-! ## Iterator adapters of provided methods, `once`, `Vec::from`, `to_string` -/

/-- [core::iter::traits::iterator::Iterator::cloned] (provided method): wraps the iterator. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::cloned"]
def core.iter.traits.iterator.Iterator.cloned.default
    {Self : Type _} {T : Type _} {Clause2_Item : Type _}
    (IteratorSelfSharedATInst : core.iter.traits.iterator.Iterator Self T)
    (cloneCloneInst : core.clone.Clone T)
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause2_Item) :
    Self → RustM (core.iter.adapters.cloned.Cloned Self) :=
  fun self => ok ⟨self⟩

/-- [core::iter::traits::iterator::Iterator::copied] (provided method): wraps the iterator. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::copied"]
def core.iter.traits.iterator.Iterator.copied.default
    {Self : Type _} {T : Type _} {Clause2_Item : Type _}
    (IteratorSelfSharedATInst : core.iter.traits.iterator.Iterator Self T)
    (markerCopyInst : core.marker.Copy T)
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause2_Item) :
    Self → RustM (core.iter.adapters.copied.Copied Self) :=
  fun self => ok ⟨self⟩

/-- [core::iter::sources::once::once]: an iterator over the one item. -/
@[rust_fun "core::iter::sources::once::once"]
def core.iter.sources.once.once {T : Type _} : T → RustM (core.iter.sources.once.Once T) :=
  fun x => ok ⟨core.option.Option.Some x⟩

/-- [core::iter::adapters::filter::{impl Iterator for Filter<I, P>}::fold]: the provided `fold`
    (drives `Filter::next`). -/
abbrev core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.fold
    {I : Type _} {P1 : Type _} {Acc : Type _} {Fold : Type _} {Clause0_Item : Type _}
    (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
    (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
      core.ops.function.FnMut P1 Clause0_Item Bool)
    (opsfunctionFnMutFoldPairAccInst : core.ops.function.FnMut Fold (Acc × Clause0_Item) Acc) :=
  core.iter.traits.iterator.Iterator.fold.default
    (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
      traitsiteratorIteratorInst opsfunctionFnMutPTupleSharedClause0_ItemBoolInst)
    opsfunctionFnMutFoldPairAccInst

/-- [core::slice::iter::{impl Iterator for Iter<'a, T>}::all]: the provided `all`. -/
abbrev core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
    {T : Type _} {F : Type _} (opsfunctionFnMutFTupleSharedATBoolInst :
      core.ops.function.FnMut F T Bool) :=
  core.iter.traits.iterator.Iterator.all.default
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
    opsfunctionFnMutFTupleSharedATBoolInst

/-- [alloc::vec::{impl From<&[T]> for Vec<T>}::from]: clones the elements. -/
@[rust_fun "alloc::vec::{core::convert::From<alloc::vec::Vec<@T>, &'0 [@T]>}::from"]
def alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from {T : Type _}
    (corecloneCloneInst : core.clone.Clone T) : Slice T → RustM (alloc.vec.Vec T) :=
  fun s => alloc.slice.Dummy.to_vec corecloneCloneInst s

/-- [alloc::string::{impl ToString for T}::to_string]. DEVIATION(std): the text is not modelled
    (the `Formatter` is `Unit`): the result is the empty string. Reached on error paths only. -/
@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]
def alloc.string.ToString.Blanket.to_string {T : Type _} (corefmtDisplayInst : core.fmt.Display T) :
    T → RustM String :=
  fun _ => ok ""

/-! ## Traits Deps would otherwise define, and their reference / container impls -/

/-- Trait declaration: [core::borrow::BorrowMut] -/
@[rust_trait "core::borrow::BorrowMut" (parentClauses := ["BorrowInst"])]
structure core.borrow.BorrowMut (Self : Type _) (Borrowed : Type _) where
  BorrowInst : core.borrow.Borrow Self Borrowed
  borrow_mut : Self → RustM (Borrowed × (Borrowed → Self))

/-- [core::borrow::{impl BorrowMut<T> for &mut T}] (aeneas erases `&mut T` to `T` with a back
    function). -/
@[reducible]
def core.Mut0T.Insts.CoreBorrowBorrowMut (T : Type _) : core.borrow.BorrowMut T T := {
  BorrowInst := core.Shared0T.Insts.CoreBorrowBorrow T
  borrow_mut := fun x => ok (x, fun y => y)
}

/-- [core::borrow::{impl BorrowMut<T> for T}::borrow_mut]: identity, with identity back function. -/
def core.borrow.BorrowMut.Blanket.borrow_mut {T : Type _} (x : T) :
    RustM (T × (T → T)) := ok (x, fun y => y)

/-- Trait implementation: [core::borrow::{impl BorrowMut<T> for T}] -/
@[reducible]
def core.borrow.BorrowMut.Blanket (T : Type _) : core.borrow.BorrowMut T T := {
  BorrowInst := { borrow := fun x => ok x }
  borrow_mut := core.borrow.BorrowMut.Blanket.borrow_mut
}

/-- Trait-level spec structure of `BorrowMut` (no obligations; see the `Lawful` structures of
    TlsCodec's `MissingCoreModels`). -/
structure core.borrow.BorrowMut.Lawful (Self : Type _) (Borrowed : Type _)
  (BorrowMutInst : core.borrow.BorrowMut Self Borrowed) : Prop where

/-- Trait-level spec structure of `Fn` (no obligations, like `FnMut` / `FnOnce` in TlsCodec's
    `MissingCoreModels`: closures may fail). Missing from hax-lean v0.3.34 and TlsCodec; referenced
    by the generated `ProofObligations.lean` (closure `Fn` impls, generic `F: Fn` bounds). -/
structure core.ops.function.Fn.Lawful (Self : Type _) (Args : Type _) (Self_Output : Type _)
  (FnInst : core.ops.function.Fn Self Args Self_Output) : Prop where

/-- Trait-level spec structure of `Iterator` (no obligations: `next` may fail for a generic
    iterator). Missing from hax-lean v0.3.34 and TlsCodec; referenced by the generated
    `ProofObligations.lean` (openmls `Iterator` impls, generic `I: Iterator` bounds). -/
structure core.iter.traits.iterator.Iterator.Lawful (Self : Type _) (Self_Item : Type _)
  (IteratorInst : core.iter.traits.iterator.Iterator Self Self_Item) : Prop where

/-- Trait-level spec structure of `Into` (no obligations). Missing from hax-lean v0.3.34 and
    TlsCodec; referenced by the generated `ProofObligations.lean` (generic `T: Into<U>` bounds). -/
structure core.convert.Into.Lawful (Self : Type _) (T : Type _)
  (IntoInst : core.convert.Into Self T) : Prop where

/-- Trait-level spec structure of `IntoIterator` (no obligations). Missing from hax-lean v0.3.34
    and TlsCodec; referenced by the generated `ProofObligations.lean` (generic `I: IntoIterator`
    bounds). -/
structure core.iter.traits.collect.IntoIterator.Lawful (Self : Type _) (Self_Item : Type _)
  (Self_IntoIter : Type _)
  (IntoIteratorInst : core.iter.traits.collect.IntoIterator Self Self_Item Self_IntoIter) :
  Prop where

/-- Trait declaration: [alloc::slice::Concat] -/
@[rust_trait "alloc::slice::Concat"]
structure alloc.slice.Concat (Self : Type _) (Item : Type _) (Self_Output : Type _) where
  concat : Self → RustM Self_Output

/-- [alloc::slice::{impl Concat<T> for [V]}::concat] (`V: Borrow<[T]>`, `T: Clone`):
    clones the elements of each borrowed slice, in order, into a new `Vec`. -/
def alloc.Slice.Insts.AllocSliceConcatTVec.concat {T V : Type _}
    (CloneInst : core.clone.Clone T) (BorrowInst : core.borrow.Borrow V (Slice T))
    (s : Slice V) : RustM (alloc.vec.Vec T) := do
  let acc ← rust_primitives.sequence.seq_empty T
  let acc ← s.val.foldlM (fun acc v => do
    let b ← BorrowInst.borrow v
    rust_primitives.sequence.seq_extend CloneInst acc b) acc
  alloc.vec.from_seq acc

/-- Trait implementation: [alloc::slice::{impl Concat<T> for [V]}] -/
@[reducible]
def alloc.Slice.Insts.AllocSliceConcatTVec {T V : Type _}
    (CloneInst : core.clone.Clone T) (BorrowInst : core.borrow.Borrow V (Slice T)) :
    alloc.slice.Concat (Slice V) T (alloc.vec.Vec T) := {
  concat := alloc.Slice.Insts.AllocSliceConcatTVec.concat CloneInst BorrowInst
}

/-- Trait declaration: [core::fmt::LowerHex] -/
@[rust_trait "core::fmt::LowerHex"]
structure core.fmt.LowerHex (Self : Type _) where
  fmt : Self → core.fmt.Formatter →
    RustM ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl LowerHex for u16}]. DEVIATION(std): the text is not modelled (the
    `Formatter` is `Unit`): writing succeeds and writes nothing. -/
@[reducible]
def core.U16.Insts.CoreFmtLowerHex : core.fmt.LowerHex Std.U16 := {
  fmt := fun _ f => ok (core.result.Result.Ok (), f)
}

/-- [core::fmt::rt::{Argument}::new_lower_hex]: as `new_display` (same DEVIATION). -/
def core.fmt.rt.Argument.new_lower_hex
    {T : Type _} (LowerHexInst : core.fmt.LowerHex T) (x : T) :
    RustM core.fmt.rt.Argument := do
  let (r, _) ← LowerHexInst.fmt x ()
  match r with
  | .Ok () => ok ⟨.Placeholder ()⟩
  | .Err _ => fail .panic

/-- [alloc::vec::{impl Eq for Vec<T>}] -/
@[reducible]
def alloc.vec.Vec.Insts.CoreCmpEq {T : Type _} (EqInst : core.cmp.Eq T) :
    core.cmp.Eq (alloc.vec.Vec T) := {
  PartialEqInst := alloc.vec.Vec.Insts.CoreCmpPartialEqVec EqInst.PartialEqInst
}

/-- [alloc::vec::{impl Debug for Vec<T>}]. DEVIATION(std): the text is not modelled (the
    `Formatter` is `Unit`): writing succeeds and writes nothing. -/
@[reducible]
def alloc.vec.Vec.Insts.CoreFmtDebug {T : Type _} (DebugInst : core.fmt.Debug T) :
    core.fmt.Debug (alloc.vec.Vec T) := {
  fmt := fun _ f => ok (core.result.Result.Ok (), f)
}

/-- [alloc::str::{impl ToOwned for str}::to_owned] -/
def alloc.Str.Insts.AllocBorrowToOwnedString.to_owned (s : Str) :
    RustM alloc.string.String :=
  alloc.string.String.Insts.CoreConvertFromShared0Str.from s

/-- [alloc::vec::{impl AsRef<[T]> for Vec<T>}::as_ref]: a `Vec` is a slice here. -/
def alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref {T : Type _} (v : alloc.vec.Vec T) :
    RustM (Slice T) :=
  ok v

/-- [core::marker::{impl Clone for PhantomData<T>}::clone]: no content. -/
def core.marker.PhantomData.Insts.CoreCloneClone.clone {T : Type _}
    (x : core.marker.PhantomData T) : RustM (core.marker.PhantomData T) :=
  ok x

/-- [core::marker::{impl PartialEq for PhantomData<T>}::eq]: no content, always equal. -/
def core.marker.PhantomData.Insts.CoreCmpPartialEqPhantomData.eq {T : Type _}
    (_ _ : core.marker.PhantomData T) : RustM Bool :=
  ok true

/-! ## Call-site shims for provided trait methods

CoreModels models a provided method of a std trait either as a structure field or
as a standalone `<Trait>.<method>.default` function. Aeneas emits calls to provided
methods as generalized field notation (`inst.map f ...`, `inst.min ...`), which
resolves to `<Trait>.<method>` and fails for the standalone ones. These shims forward
to the `.default` function (same argument order as at the call sites). -/

/-- [core::cmp::Ord::min] (provided method): `self` if `self <= other`, else `other`
    (std: `min_by(self, other, Ord::cmp)`, which returns `self` when equal). -/
def core.cmp.Ord.min.default {Self : Type _} (OrdInst : core.cmp.Ord Self)
    (self other : Self) : RustM Self := do
  let o ← OrdInst.cmp self other
  match o with
  | core.cmp.Ordering.Greater => ok other
  | _ => ok self

/-- Call-site shim: `inst.min other` on `inst : core.cmp.Ord T`. -/
def core.cmp.Ord.min {Self : Type _} (OrdInst : core.cmp.Ord Self)
    (self other : Self) : RustM Self :=
  core.cmp.Ord.min.default OrdInst self other

/-- Call-site shim: `inst.map FnMutInst self f` on `inst : core.iter.traits.iterator.Iterator`. -/
def core.iter.traits.iterator.Iterator.map {Self O F Clause0_Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (FnMutInst : core.ops.function.FnMut F Clause0_Item O)
    (self : Self) (f : F) : RustM (core.iter.adapters.map.Map Self F) :=
  core.iter.traits.iterator.Iterator.map.default IteratorInst FnMutInst self f

/-- Call-site shim: `inst.filter_map FnMutInst self f`. -/
def core.iter.traits.iterator.Iterator.filter_map {Self B F Clause0_Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (FnInst : core.ops.function.FnMut F Clause0_Item (core.option.Option B))
    (self : Self) (f : F) : RustM (core.iter.adapters.filter_map.FilterMap Self F) :=
  core.iter.traits.iterator.Iterator.filter_map.default IteratorInst FnInst self f

/-- [core::iter::traits::iterator::Iterator::peekable] (provided method): nothing peeked yet. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::peekable"]
def core.iter.traits.iterator.Iterator.peekable.default
    {Self : Type _} {Clause0_Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item) :
    Self → RustM (core.iter.adapters.peekable.Peekable Self Clause0_Item) :=
  fun self => ok ⟨self, none⟩

/-- Call-site shim: `inst.peekable self`. -/
def core.iter.traits.iterator.Iterator.peekable {Self : Type _} {Clause0_Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item) (self : Self) :
    RustM (core.iter.adapters.peekable.Peekable Self Clause0_Item) :=
  core.iter.traits.iterator.Iterator.peekable.default IteratorInst self

/-- Call-site shim: `inst.read_to_end self buf`. The call sites take the 3-tuple
    `(result, reader, buffer)`: the backward function of `.default` (the identity on
    the reader) is dropped. -/
def alloc.io.read.Read.read_to_end {Self : Type _} (ReadInst : alloc.io.read.Read Self)
    (self : Self) (buf : alloc.vec.Vec Std.U8) :
    RustM ((core.result.Result Std.Usize core.io.error.Error) × Self × alloc.vec.Vec Std.U8) := do
  let (r, s, v, _) ← alloc.io.read.Read.read_to_end.default ReadInst self buf
  ok (r, s, v)

/-! ## Other items named differently by the extraction -/

/-- [bool::then]: `Some(f())` if `self`, else `None` (`f` is the closure value, its
    `FnOnce<()>` instance is passed first). -/
def core.bool.Bool.then {T F : Type _} (FnOnceInst : core.ops.function.FnOnce F Unit T)
    (self : Bool) (f : F) : RustM (core.option.Option T) :=
  if self then do
    let r ← FnOnceInst.call_once f ()
    ok (core.option.Option.Some r)
  else ok core.option.Option.None

/-- [tls_codec::{impl DeserializeBytes for Box<T>}::tls_deserialize_bytes]: TlsCodec names
    it without the `tls_codec.` crate prefix. -/
def tls_codec.Box.Insts.Tls_codecDeserializeBytes.tls_deserialize_bytes
    {T : Type _} (DeserializeBytesInst : tls_codec.DeserializeBytes T) (bytes : Slice Std.U8) :
    RustM (core.result.Result (T × (Slice Std.U8)) tls_codec.Error) :=
  _root_.Box.Insts.Tls_codecDeserializeBytes.tls_deserialize_bytes DeserializeBytesInst bytes

/-! ## Integer bit operations -/

/-- Number of trailing one bits of `n`, looking at `fuel` bits at most. -/
def trailingOnesNat : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 1 then trailingOnesNat fuel (n / 2) + 1 else 0

/-- [core::num::{u32}::trailing_ones]: the number of trailing one bits (at most 32).
    Executable model (the generated `Deps.lean` would declare it as an axiom). -/
@[rust_fun "core::num::{u32}::trailing_ones"]
def core.num.U32.trailing_ones (x : Std.U32) : RustM Std.U32 :=
  ok ⟨ trailingOnesNat 32 x.val ⟩

/-! ## `HashSet`

Model: the elements in insertion order, without duplicates (by the `Eq`
instance). Rust's iteration order is unspecified; code whose result depends on
it cannot be compared with Rust run by run. Membership is linear. -/

/-- [std::collections::hash::set::HashSet] -/
structure std.collections.hash.set.HashSet (T : Type _) (S : Type _) (A : Type _) where
  elems : List T

/-- Whether `x` is in `l`, by `eq`. -/
def listMemBy {T Q : Type _} (eq : T → Q → RustM Bool) (x : Q) : List T → RustM Bool
  | [] => ok false
  | y :: ys => do
    let b ← eq y x
    if b then ok true else listMemBy eq x ys

/-- [std::collections::hash::set::{HashSet<T, RandomState, Global>}::new] -/
def std.collections.hash.set.HashSetTRandomStateGlobal.new (T : Type _) :
    RustM (std.collections.hash.set.HashSet T std.hash.random.RandomState alloc.alloc.Global) :=
  ok ⟨[]⟩

/-- [std::collections::hash::set::{HashSet<T, RandomState, Global>}::with_capacity] -/
def std.collections.hash.set.HashSetTRandomStateGlobal.with_capacity (T : Type _) (_ : Std.Usize) :
    RustM (std.collections.hash.set.HashSet T std.hash.random.RandomState alloc.alloc.Global) :=
  ok ⟨[]⟩

/-- [std::collections::hash::set::{impl Default for HashSet<T, S, Global>}::default] -/
def std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
    (T : Type _) {S : Type _} (_ : core.default.Default S) :
    RustM (std.collections.hash.set.HashSet T S alloc.alloc.Global) :=
  ok ⟨[]⟩

/-- [std::collections::hash::set::{HashSet<T, S, A>}::is_empty] -/
def std.collections.hash.set.HashSet.is_empty {T S A : Type _}
    (s : std.collections.hash.set.HashSet T S A) : RustM Bool :=
  ok s.elems.isEmpty

end CoreModels
