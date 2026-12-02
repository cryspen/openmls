/- Executable models of dependency items whose signatures mention items of the
generated `Deps.lean` (traits such as `core.hash.BuildHasher`), so they cannot
live in `MissingStdModels.lean` (which `Deps.lean` imports).

Hand-written. `scripts/gen_deps.py` skips the names defined here (`def` /
`opaque` at the start of a line), as it skips the items the environment
already defines. Models of the types live in `MissingStdModels.lean`.

Models: `HashMap` (`get`, `insert`, `entry`), `HashSet` (`from_iter`, `intersection`,
`Intersection::next`), `BTreeSet` (type, `new`, `insert`, `contains`), `BTreeMap::iter`,
`Atomic<bool>` (`new`, `load`), the `log` levels (logging switched off) and the label of
`Secret::kdf_expand_label`; the models that need no item of `Deps.lean` (time, `Peekable`,
`Filter::fold`, `Vec::from`, ...) are in `MissingStdModels.lean`. They are tested by
`Harness/ModelsTest.lean`.

`Deps.lean` refers to `Lawful` structures (empty `Prop` structures, the trait-level contracts
that the generated `Extraction/Specs.lean` refers to; the dependency traits have none):
`gen_deps.py` emits them, except `core.iter.traits.collect.Extend.Lawful`, which is in
`scripts/deps_prologue.lean` next to `Extend`. Those of the core traits that hax-lean v0.3.34
and TlsCodec lack (`Fn`, `Iterator`, `Into`, `IntoIterator`, `BorrowMut`) are in
`MissingStdModels.lean`.

One hand edit of `Deps.lean`, to redo after a regeneration: `gen_deps.py` emits
`openmls_traits.crypto.OpenMlsCrypto.Lawful` empty; it has the field `hash_total` (`hash`
returns, trust base T1 of `TrustBase.lean`). The generated spec of `PublicGroup::validate_commit`
is generic over `OpenMlsCrypto` and takes this structure as a hypothesis: it is how the proof
assumes that the crypto provider's `hash` returns. -/
module

public import OpenmlsFull.Assumptions.Deps
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedVariables false

namespace openmls

/-! ## `HashSet` (type and other methods: `MissingStdModels.lean`) -/

/-- [std::collections::hash::set::{HashSet<T, S, A>}::contains] -/
def std.collections.hash.set.HashSet.contains {T S A Q Clause2_Hasher : Type _}
    (_ : core.cmp.Eq T) (_ : core.hash.Hash T)
    (_ : core.hash.BuildHasher S Clause2_Hasher)
    (BorrowInst : core.borrow.Borrow T Q) (_ : core.hash.Hash Q) (EqQInst : core.cmp.Eq Q)
    (s : std.collections.hash.set.HashSet T S A) (x : Q) : RustM Bool :=
  listMemBy (fun y x => do
    let y ← BorrowInst.borrow y
    EqQInst.PartialEqInst.eq y x) x s.elems

/-- [std::collections::hash::set::{HashSet<T, S, A>}::insert]: `true` iff `x` was not there. -/
def std.collections.hash.set.HashSet.insert {T S A Clause2_Hasher : Type _}
    (EqInst : core.cmp.Eq T) (_ : core.hash.Hash T)
    (_ : core.hash.BuildHasher S Clause2_Hasher)
    (s : std.collections.hash.set.HashSet T S A) (x : T) :
    RustM (Bool × std.collections.hash.set.HashSet T S A) := do
  let b ← listMemBy EqInst.PartialEqInst.eq x s.elems
  if b then ok (false, s) else ok (true, ⟨s.elems ++ [x]⟩)


/-- The elements of `l` that are in `other` (by `eq`), in the order of `l`. -/
def listFilterMemBy {T : Type _} (eq : T → T → RustM Bool) (other : List T) :
    List T → RustM (List T)
  | [] => ok []
  | x :: xs => do
    let b ← listMemBy eq x other
    let r ← listFilterMemBy eq other xs
    ok (if b then x :: r else r)

/-- [std::collections::hash::set::{HashSet<T, S, A>}::intersection]: the elements of `self` that
    are in `other`. Computed eagerly (Rust: lazily; only `next` observes it). -/
def std.collections.hash.set.HashSet.intersection {T S A Clause2_Hasher : Type _}
    (EqInst : core.cmp.Eq T) (_ : core.hash.Hash T)
    (_ : core.hash.BuildHasher S Clause2_Hasher)
    (self other : std.collections.hash.set.HashSet T S A) :
    RustM (std.collections.hash.set.Intersection T S A) := do
  let l ← listFilterMemBy EqInst.PartialEqInst.eq other.elems self.elems
  ok ⟨l⟩

/-- [std::collections::hash::set::{impl Iterator for Intersection<'a, T, S, A>}::next]: pops the
    first remaining element. -/
def std.collections.hash.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
    {T S A Clause2_Hasher : Type _}
    (_ : core.cmp.Eq T) (_ : core.hash.Hash T)
    (_ : core.hash.BuildHasher S Clause2_Hasher)
    (self : std.collections.hash.set.Intersection T S A) :
    RustM ((Option T) × (std.collections.hash.set.Intersection T S A)) :=
  match self.items with
  | [] => ok (none, self)
  | x :: xs => ok (some x, ⟨xs⟩)

/-- Trait implementation: [std::collections::hash::set::{impl Iterator<&'a T> for Intersection}] -/
@[reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<std::collections::hash::set::Intersection<'a, @T, @S, @A>, &'a @T>"]
def std.collections.hash.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT
    {T : Type _} {S : Type _} (A : Type _) {Clause2_Hasher : Type _}
    (corecmpEqInst : core.cmp.Eq T) (corehashHashInst : core.hash.Hash T)
    (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
    core.iter.traits.iterator.Iterator (std.collections.hash.set.Intersection T S A) T := {
  next := std.collections.hash.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
    corecmpEqInst corehashHashInst corehashBuildHasherInst
}

/-- One step of `HashSet::from_iter`: append `x` unless an element equal to it is there. -/
def hashSetCollectStep {T : Type _} (eq : T → T → RustM Bool) (acc : List T) (x : T) :
    RustM (List T) := do
  let b ← listMemBy eq x acc
  ok (if b then acc else acc ++ [x])

/-- The loop of `HashSet::from_iter` (`extend`): inserts the items `next` yields, in order. -/
def hashSetCollect {I T : Type _} (eq : T → T → RustM Bool)
    (inst : core.iter.traits.iterator.Iterator I T) (it : I) (acc : List T) :
    RustM (List T) :=
  loop (fun (p : I × List T) => do
      let (o, it1) ← inst.next p.1
      match o with
      | core.option.Option.Some x =>
        let acc1 ← hashSetCollectStep eq p.2 x
        ok (cont (it1, acc1))
      | core.option.Option.None => ok (done p.2))
    (it, acc)

/-- [std::collections::hash::set::{impl FromIterator<T> for HashSet<T, S, Global>}::from_iter]:
    inserts the yielded items one by one (duplicates, by the `Eq` instance, are dropped). -/
def std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter
    {T S I Clause2_Hasher Clause4_IntoIter : Type _}
    (EqInst : core.cmp.Eq T) (_ : core.hash.Hash T)
    (_ : core.hash.BuildHasher S Clause2_Hasher) (_ : core.default.Default S)
    (IntoIterInst : core.iter.traits.collect.IntoIterator I T Clause4_IntoIter) (i : I) :
    RustM (std.collections.hash.set.HashSet T S alloc.alloc.Global) := do
  let it ← IntoIterInst.into_iter i
  let l ← hashSetCollect EqInst.PartialEqInst.eq IntoIterInst.iteratorIteratorInst it []
  ok ⟨l⟩

/-- Trait implementation: [std::collections::hash::set::{impl FromIterator<T> for HashSet<T, S, Global>}] -/
@[reducible, rust_trait_impl
  "core::iter::traits::collect::FromIterator<std::collections::hash::set::HashSet<@T, @S, alloc::alloc::Global>, @T>"]
def std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator
    {T : Type _} {S : Type _} {Clause2_Hasher : Type _} (corecmpEqInst : core.cmp.Eq T)
    (corehashHashInst : core.hash.Hash T)
    (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
    (coredefaultDefaultInst : core.default.Default S) :
    core.iter.traits.collect.FromIterator
      (std.collections.hash.set.HashSet T S alloc.alloc.Global) T := {
  from_iter := fun {I : Type} {Clause0_IntoIter : Type}
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator I T Clause0_IntoIter) =>
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter
      corecmpEqInst corehashHashInst corehashBuildHasherInst coredefaultDefaultInst
      coreitertraitscollectIntoIteratorInst
}

/-! ## `HashMap` (type, `new`, `default`, entries: `MissingStdModels.lean`) -/

/-- The value of the entry whose key is `q` (`eq stored query`). -/
def hashMapGet {K V Q : Type _} (eq : K → Q → RustM Bool) (q : Q) :
    List (K × V) → RustM (Option V)
  | [] => ok none
  | (k, v) :: rest => do
    let b ← eq k q
    if b then ok (some v) else hashMapGet eq q rest

/-- Insert or replace (the stored key is kept on replacement); the old value. -/
def hashMapInsert {K V : Type _} (eq : K → K → RustM Bool) (k : K) (v : V) :
    List (K × V) → RustM ((Option V) × List (K × V))
  | [] => ok (none, [(k, v)])
  | (k', v') :: rest => do
    let b ← eq k' k
    if b then ok (some v', (k', v) :: rest)
    else do
      let (o, r) ← hashMapInsert eq k v rest
      ok (o, (k', v') :: r)

/-- Split the entries around the one with key `k`: `(before, entry, after)`. -/
def hashMapSplit {K V : Type _} (eq : K → K → RustM Bool) (k : K) :
    List (K × V) → RustM (Option (List (K × V) × (K × V) × List (K × V)))
  | [] => ok none
  | x :: rest => do
    let b ← eq x.1 k
    if b then ok (some ([], x, rest))
    else do
      let r ← hashMapSplit eq k rest
      match r with
      | none => ok none
      | some (bf, kv, af) => ok (some (x :: bf, kv, af))

/-- [std::collections::hash::map::{HashMap<K, V, S, A>}::get] -/
def std.collections.hash.map.HashMap.get {K V S A Q Clause2_Hasher : Type _}
    (_ : core.cmp.Eq K) (_ : core.hash.Hash K)
    (_ : core.hash.BuildHasher S Clause2_Hasher)
    (BorrowInst : core.borrow.Borrow K Q) (_ : core.hash.Hash Q) (EqQInst : core.cmp.Eq Q)
    (m : std.collections.hash.map.HashMap K V S A) (q : Q) : RustM (Option V) :=
  hashMapGet (fun k q => do
    let k' ← BorrowInst.borrow k
    EqQInst.PartialEqInst.eq k' q) q m.entries

/-- [std::collections::hash::map::{HashMap<K, V, S, A>}::insert]: the previous value, if any. -/
def std.collections.hash.map.HashMap.insert {K V S A Clause2_Hasher : Type _}
    (EqInst : core.cmp.Eq K) (_ : core.hash.Hash K)
    (_ : core.hash.BuildHasher S Clause2_Hasher)
    (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) :
    RustM ((Option V) × (std.collections.hash.map.HashMap K V S A)) := do
  let (o, l) ← hashMapInsert EqInst.PartialEqInst.eq k v m.entries
  ok (o, ⟨l⟩)

/-- Rebuild the map from an entry (the back function of `HashMap::entry`). -/
def hashMapOfEntry {K V S A : Type _} :
    std.collections.hash.map.Entry K V A → std.collections.hash.map.HashMap K V S A
  | .Occupied o => ⟨o.before ++ o.kv :: o.after⟩
  | .Vacant v => ⟨v.entries ++ (match v.val with | some x => [(v.key, x)] | none => [])⟩

/-- [std::collections::hash::map::{HashMap<K, V, S, A>}::entry]: `Occupied` if a key equal to
    `k` is there, else `Vacant`; with the function that puts the (modified) entry back. -/
def std.collections.hash.map.HashMap.entry {K V S A Clause2_Hasher : Type _}
    (EqInst : core.cmp.Eq K) (_ : core.hash.Hash K)
    (_ : core.hash.BuildHasher S Clause2_Hasher)
    (m : std.collections.hash.map.HashMap K V S A) (k : K) :
    RustM ((std.collections.hash.map.Entry K V A) ×
      (std.collections.hash.map.Entry K V A → std.collections.hash.map.HashMap K V S A)) := do
  let r ← hashMapSplit EqInst.PartialEqInst.eq k m.entries
  match r with
  | some (bf, kv, af) => ok (.Occupied ⟨bf, kv, af⟩, hashMapOfEntry)
  | none => ok (.Vacant ⟨m.entries, k, none⟩, hashMapOfEntry)

/-! ## `BTreeSet`, `BTreeMap::iter`

Sorted by the `Ord` instance's `cmp`, without duplicates. The type shadows CoreModels' (a pair of
options, in `CoreModels.alloc`) inside `namespace openmls`. -/

/-- [alloc::collections::btree::set::BTreeSet]: the elements in `cmp` order. -/
structure alloc.collections.btree.set.BTreeSet (T : Type _) (A : Type _) where
  elems : List T

/-- [alloc::collections::btree::set::{BTreeSet<T, Global>}::new] -/
def alloc.collections.btree.set.BTreeSetTGlobal.new (T : Type _) :
    RustM (alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) :=
  ok ⟨[]⟩

/-- Sorted insertion; `true` iff `x` was not there (`cmp = Equal`). -/
def sortedInsert {T : Type _} (cmp : T → T → RustM core.cmp.Ordering) (x : T) :
    List T → RustM (Bool × List T)
  | [] => ok (true, [x])
  | y :: ys => do
    let o ← cmp x y
    match o with
    | .Less => ok (true, x :: y :: ys)
    | .Equal => ok (false, y :: ys)
    | .Greater => do
      let (b, r) ← sortedInsert cmp x ys
      ok (b, y :: r)

/-- Whether some element compares `Equal` to `x`. -/
def sortedMem {T Q : Type _} (cmp : T → Q → RustM core.cmp.Ordering) (x : Q) :
    List T → RustM Bool
  | [] => ok false
  | y :: ys => do
    let o ← cmp y x
    match o with
    | .Equal => ok true
    | _ => sortedMem cmp x ys

/-- [alloc::collections::btree::set::{BTreeSet<T, A>}::contains] -/
def alloc.collections.btree.set.BTreeSet.contains {T A Q : Type _}
    (_ : core.alloc.AllocatorClone A) (BorrowInst : core.borrow.Borrow T Q)
    (_ : core.cmp.Ord T) (OrdQInst : core.cmp.Ord Q)
    (s : alloc.collections.btree.set.BTreeSet T A) (x : Q) : RustM Bool :=
  sortedMem (fun y x => do
    let y' ← BorrowInst.borrow y
    OrdQInst.cmp y' x) x s.elems

/-- [alloc::collections::btree::set::{BTreeSet<T, A>}::insert]: `true` iff `x` was not there. -/
def alloc.collections.btree.set.BTreeSet.insert {T A : Type _}
    (_ : core.alloc.AllocatorClone A) (OrdInst : core.cmp.Ord T)
    (s : alloc.collections.btree.set.BTreeSet T A) (x : T) :
    RustM (Bool × (alloc.collections.btree.set.BTreeSet T A)) := do
  let (b, l) ← sortedInsert OrdInst.cmp x s.elems
  ok (b, ⟨l⟩)

/-- [alloc::collections::btree::map::{BTreeMap<K, V, A>}::iter]: the entries in key order. -/
def alloc.collections.btree.map.BTreeMap.iter {K V A : Type _}
    (_ : core.alloc.AllocatorClone A) (m : alloc.collections.btree.map.BTreeMap K V A) :
    RustM (alloc.collections.btree.map.Iter K V) :=
  ok ⟨m.entries⟩

/-! ## `AtomicBool` (type: `MissingStdModels.lean`) -/

/-- [core::sync::atomic::{Atomic<bool, Align1<u8>>}::new] -/
def core.sync.atomic.AtomicBoolAlign1U8.new (b : Bool) :
    RustM (core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8)) :=
  ok ⟨b⟩

/-- [core::sync::atomic::{Atomic<bool, Align1<u8>>}::load]: the value (single-threaded model). -/
def core.sync.atomic.AtomicBoolAlign1U8.load
    (a : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8))
    (_ : core.sync.atomic.Ordering) : RustM Bool :=
  ok a.val

/-! ## `log`

The harness runs without a logger: every level is switched off. `max_level` and
`STATIC_MAX_LEVEL` are `Off`, so the `log::trace!` / `debug!` ... guards of the
extracted code (`Level::Trace <= STATIC_MAX_LEVEL`) are false and the formatting
behind them (`fmt` stubs) is dead. Deviation: Rust's `STATIC_MAX_LEVEL` is `Trace`
without the `max_level_*` features; `max_level()` is `Off` without a logger. -/

/-- Numeric value of a `Level` (the `as usize` cast of the `log` crate: `Error = 1` ...). -/
def log.Level.rank : log.Level → Nat
  | .Error => 1 | .Warn => 2 | .Info => 3 | .Debug => 4 | .Trace => 5

/-- Numeric value of a `LevelFilter` (`Off = 0`, then as `Level`). -/
def log.LevelFilter.rank : log.LevelFilter → Nat
  | .Off => 0 | .Error => 1 | .Warn => 2 | .Info => 3 | .Debug => 4 | .Trace => 5

/-- [log::max_level]: model, always `Off`. -/
def log.max_level : RustM log.LevelFilter := ok .Off

/-- [log::STATIC_MAX_LEVEL]: model, `Off`. -/
def log.STATIC_MAX_LEVEL : RustM log.LevelFilter := ok .Off

/-- [log::{impl PartialEq<LevelFilter> for Level}::eq]: equality of the numeric values. -/
def log.Level.Insts.CoreCmpPartialEqLevelFilter.eq (l : log.Level) (f : log.LevelFilter) :
    RustM Bool :=
  ok (decide (l.rank = f.rank))

/-- [log::{impl PartialOrd<LevelFilter> for Level}::partial_cmp]: order of the numeric values. -/
def log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp (l : log.Level)
    (f : log.LevelFilter) : RustM (Option core.cmp.Ordering) :=
  ok (some (if l.rank < f.rank then .Less else if l.rank = f.rank then .Equal else .Greater))

/-- Trait implementation: [log::{impl PartialEq<LevelFilter> for Level}] -/
@[reducible, rust_trait_impl "core::cmp::PartialEq<log::Level, log::LevelFilter>"]
def log.Level.Insts.CoreCmpPartialEqLevelFilter : core.cmp.PartialEq log.Level log.LevelFilter := {
  eq := log.Level.Insts.CoreCmpPartialEqLevelFilter.eq
  ne := fun l f => do
    let b ← log.Level.Insts.CoreCmpPartialEqLevelFilter.eq l f
    ok (!b)
}

/-- Trait implementation: [log::{impl PartialOrd<LevelFilter> for Level}] (the comparison
    methods are those of `Ordering`, from `partial_cmp`). -/
@[reducible, rust_trait_impl "core::cmp::PartialOrd<log::Level, log::LevelFilter>"]
def log.Level.Insts.CoreCmpPartialOrdLevelFilter : core.cmp.PartialOrd log.Level log.LevelFilter := {
  PartialEqInst := log.Level.Insts.CoreCmpPartialEqLevelFilter
  partial_cmp := log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp
  lt := fun l f => ok (decide (l.rank < f.rank))
  le := fun l f => ok (decide (l.rank ≤ f.rank))
  gt := fun l f => ok (decide (l.rank > f.rank))
  ge := fun l f => ok (decide (l.rank ≥ f.rank))
}

/-! ## `format!`

`core.fmt.Arguments` is `Unit` in CoreModels: a `format!` loses its text (`alloc.fmt.format`
returns ""). `scripts/fix_format.py` rewrites the one live use, the label of
`Secret::kdf_expand_label`, to call this. -/

/-- The `format!("MLS 1.0 {label}")` of `kdf_expand_label`. -/
def fmt_mls_label (label : Str) : RustM String :=
  ok ("MLS 1.0 " ++ String.fromUTF8! ⟨(label.val.map fun b => b.val.toUInt8).toArray⟩)

/-! ## Small instances of `core` / `alloc` / `serde` items -/

/-- Trait implementation: [alloc::alloc::{impl AllocatorClone for Global}]: `Global` is a unit
    type, cloning is the identity. -/
def alloc.alloc.Global.Insts.CoreAllocAllocatorClone : core.alloc.AllocatorClone alloc.alloc.Global :=
  ⟨⟨fun x => ok x, fun _ y => ok y⟩⟩

/-- Trait implementation: [serde_core::de::{impl DeserializeOwned for T}]: `DeserializeOwned` has
    no members here. -/
def serde_core.de.DeserializeOwned.Blanket {T : Type _}
    (_ : serde_core.de.Deserialize T) : serde_core.de.DeserializeOwned T := ⟨⟩

/-- [core::option::{impl IntoIterator for Option<T>}::into_iter]: the iterator holds the item. -/
def core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type _}
    (o : Option T) : RustM (core.option.IntoIter T) :=
  ok ⟨o⟩

/-- Trait implementation: [core::option::{impl IntoIterator for Option<T>}]: the iterator
    holds the pending item (`core.option.IntoIter`, `MissingStdModels.lean`). -/
def core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (T : Type _) :
    core.iter.traits.collect.IntoIterator (Option T) T (core.option.IntoIter T) := {
  iteratorIteratorInst := core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator T
  into_iter := core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
}

/-- [core::option::{impl From<T> for Option<T>}::from]: `Some x`. -/
def core.option.Option.Insts.CoreConvertFrom.from {T : Type _} (x : T) : RustM (Option T) :=
  ok (some x)

/-- Trait implementation: [core::option::{impl From<T> for Option<T>}] -/
@[reducible, rust_trait_impl "core::convert::From<core::option::Option<@T>, @T>"]
def core.option.Option.Insts.CoreConvertFrom (T : Type _) : core.convert.From (Option T) T := {
  «from» := core.option.Option.Insts.CoreConvertFrom.from
}

/-- [core::borrow::{impl Borrow<T> for T}::borrow]: the identity. -/
def core.borrow.Borrow.Blanket.borrow {T : Type _} (x : T) : RustM T := ok x

/-- Trait implementation: [core::borrow::{impl Borrow<T> for T}] -/
@[reducible, rust_trait_impl "core::borrow::Borrow<@T, @T>"]
def core.borrow.Borrow.Blanket (T : Type _) : core.borrow.Borrow T T := {
  borrow := core.borrow.Borrow.Blanket.borrow
}

/-- [core::ops::bit::{impl BitXor<&u8> for &u8}::bitxor]: bitwise xor (references are erased). -/
def core.Shared1U8.Insts.CoreOpsBitBitXorShared0U8U8.bitxor (x y : Std.U8) : RustM Std.U8 :=
  ok (x ^^^ y)

/-- [alloc::slice::{[T]}::concat]: the `concat` of the `Concat` instance. -/
def alloc.slice.Slice.concat {T Item Clause0_Output : Type _}
    (ConcatInst : alloc.slice.Concat (Slice T) Item Clause0_Output) :
    Slice T → RustM Clause0_Output :=
  ConcatInst.concat

/-- [core::iter::sources::repeat_with::repeat_with]: the generator closure. -/
def core.iter.sources.repeat_with.repeat_with {A F : Type _}
    (_ : core.ops.function.FnMut F Unit A) :
    F → RustM (core.iter.sources.repeat_with.RepeatWith F) :=
  fun f => ok ⟨f⟩

/-! ## `openmls_traits` types: the `Ciphersuite` tables

Hand-written from `traits/src/types.rs` (`Ciphersuite::algorithms`, `HashType::size`,
`AeadType::{tag,key,nonce}_size`), the ciphersuites of the default features (RFC 9420
suites 1 to 7; the `draft-ietf-mls-pq-ciphersuites` ones are not extracted). -/

/-- Rust's `HashType::size`. -/
def openmls_traits.types.HashType.size' : openmls_traits.types.HashType → Nat
  | .Sha2_256 => 32 | .Sha2_384 => 48 | .Sha2_512 => 64

/-- Rust's `AeadType::key_size`. -/
def openmls_traits.types.AeadType.key_size' : openmls_traits.types.AeadType → Nat
  | .Aes128Gcm => 16 | .Aes256Gcm => 32 | .ChaCha20Poly1305 => 32

/-- [openmls_traits::types::Ciphersuite::hash_algorithm] -/
def openmls_traits.types.Ciphersuite.hash_algorithm :
    openmls_traits.types.Ciphersuite → RustM openmls_traits.types.HashType
  | .MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 => ok .Sha2_256
  | .MLS_128_DHKEMP256_AES128GCM_SHA256_P256 => ok .Sha2_256
  | .MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 => ok .Sha2_256
  | .MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 => ok .Sha2_512
  | .MLS_256_DHKEMP521_AES256GCM_SHA512_P521 => ok .Sha2_512
  | .MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 => ok .Sha2_512
  | .MLS_256_DHKEMP384_AES256GCM_SHA384_P384 => ok .Sha2_384

/-- [openmls_traits::types::Ciphersuite::signature_algorithm] -/
def openmls_traits.types.Ciphersuite.signature_algorithm :
    openmls_traits.types.Ciphersuite → RustM openmls_traits.types.SignatureScheme
  | .MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 => ok .ED25519
  | .MLS_128_DHKEMP256_AES128GCM_SHA256_P256 => ok .ECDSA_SECP256R1_SHA256
  | .MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 => ok .ED25519
  | .MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 => ok .ED448
  | .MLS_256_DHKEMP521_AES256GCM_SHA512_P521 => ok .ECDSA_SECP521R1_SHA512
  | .MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 => ok .ED448
  | .MLS_256_DHKEMP384_AES256GCM_SHA384_P384 => ok .ECDSA_SECP384R1_SHA384

/-- [openmls_traits::types::Ciphersuite::aead_algorithm] -/
def openmls_traits.types.Ciphersuite.aead_algorithm :
    openmls_traits.types.Ciphersuite → RustM openmls_traits.types.AeadType
  | .MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 => ok .Aes128Gcm
  | .MLS_128_DHKEMP256_AES128GCM_SHA256_P256 => ok .Aes128Gcm
  | .MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 => ok .ChaCha20Poly1305
  | .MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 => ok .Aes256Gcm
  | .MLS_256_DHKEMP521_AES256GCM_SHA512_P521 => ok .Aes256Gcm
  | .MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 => ok .ChaCha20Poly1305
  | .MLS_256_DHKEMP384_AES256GCM_SHA384_P384 => ok .Aes256Gcm

/-- [openmls_traits::types::Ciphersuite::hpke_config]: `(kem, kdf, aead)`, where the HPKE AEAD is
    the MLS AEAD (`hpke_aead_algorithm`). -/
def openmls_traits.types.Ciphersuite.hpke_config :
    openmls_traits.types.Ciphersuite → RustM openmls_traits.types.HpkeConfig
  | .MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 => ok (openmls_traits.types.HpkeKemType.DhKem25519, openmls_traits.types.HpkeKdfType.HkdfSha256, openmls_traits.types.HpkeAeadType.AesGcm128)
  | .MLS_128_DHKEMP256_AES128GCM_SHA256_P256 => ok (openmls_traits.types.HpkeKemType.DhKemP256, openmls_traits.types.HpkeKdfType.HkdfSha256, openmls_traits.types.HpkeAeadType.AesGcm128)
  | .MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 =>
      ok (openmls_traits.types.HpkeKemType.DhKem25519, openmls_traits.types.HpkeKdfType.HkdfSha256, openmls_traits.types.HpkeAeadType.ChaCha20Poly1305)
  | .MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 => ok (openmls_traits.types.HpkeKemType.DhKem448, openmls_traits.types.HpkeKdfType.HkdfSha512, openmls_traits.types.HpkeAeadType.AesGcm256)
  | .MLS_256_DHKEMP521_AES256GCM_SHA512_P521 => ok (openmls_traits.types.HpkeKemType.DhKemP521, openmls_traits.types.HpkeKdfType.HkdfSha512, openmls_traits.types.HpkeAeadType.AesGcm256)
  | .MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 =>
      ok (openmls_traits.types.HpkeKemType.DhKem448, openmls_traits.types.HpkeKdfType.HkdfSha512, openmls_traits.types.HpkeAeadType.ChaCha20Poly1305)
  | .MLS_256_DHKEMP384_AES256GCM_SHA384_P384 => ok (openmls_traits.types.HpkeKemType.DhKemP384, openmls_traits.types.HpkeKdfType.HkdfSha384, openmls_traits.types.HpkeAeadType.AesGcm256)

/-- [openmls_traits::types::Ciphersuite::hash_length]: `hash_algorithm().size()`. -/
def openmls_traits.types.Ciphersuite.hash_length (cs : openmls_traits.types.Ciphersuite) :
    RustM Std.Usize := do
  let h ← openmls_traits.types.Ciphersuite.hash_algorithm cs
  ok ⟨BitVec.ofNat _ h.size'⟩

/-- [openmls_traits::types::Ciphersuite::mac_length]: the tag size of every AEAD is 16. -/
def openmls_traits.types.Ciphersuite.mac_length (_ : openmls_traits.types.Ciphersuite) :
    RustM Std.Usize :=
  ok ⟨BitVec.ofNat _ 16⟩

/-- [openmls_traits::types::Ciphersuite::aead_key_length]: `aead_algorithm().key_size()`. -/
def openmls_traits.types.Ciphersuite.aead_key_length (cs : openmls_traits.types.Ciphersuite) :
    RustM Std.Usize := do
  let a ← openmls_traits.types.Ciphersuite.aead_algorithm cs
  ok ⟨BitVec.ofNat _ a.key_size'⟩

/-- [openmls_traits::types::Ciphersuite::aead_nonce_length]: every AEAD has a 12-byte nonce. -/
def openmls_traits.types.Ciphersuite.aead_nonce_length (_ : openmls_traits.types.Ciphersuite) :
    RustM Std.Usize :=
  ok ⟨BitVec.ofNat _ 12⟩

/-- Clones of the plain `openmls_traits` enums: the identity. -/
def openmls_traits.types.Ciphersuite.Insts.CoreCloneClone.clone
    (x : openmls_traits.types.Ciphersuite) : RustM openmls_traits.types.Ciphersuite := ok x

def openmls_traits.types.AeadType.Insts.CoreCloneClone.clone
    (x : openmls_traits.types.AeadType) : RustM openmls_traits.types.AeadType := ok x

def openmls_traits.types.SignatureScheme.Insts.CoreCloneClone.clone
    (x : openmls_traits.types.SignatureScheme) : RustM openmls_traits.types.SignatureScheme := ok x

/-- [openmls_traits::types::{impl From<Ciphersuite> for VerifiableCiphersuite}::from]: the code point
    (`VerifiableCiphersuite` is a `u16`). -/
def openmls_traits.types.VerifiableCiphersuite.Insts.CoreConvertFromCiphersuite.from
    (cs : openmls_traits.types.Ciphersuite) : RustM openmls_traits.types.VerifiableCiphersuite :=
  ok (match cs with
    | .MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 => 1#u16
    | .MLS_128_DHKEMP256_AES128GCM_SHA256_P256 => 2#u16
    | .MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 => 3#u16
    | .MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 => 4#u16
    | .MLS_256_DHKEMP521_AES256GCM_SHA512_P521 => 5#u16
    | .MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 => 6#u16
    | .MLS_256_DHKEMP384_AES256GCM_SHA384_P384 => 7#u16)

/-- Trait implementation: [openmls_traits::types::{impl From<Ciphersuite> for VerifiableCiphersuite}] -/
@[reducible, rust_trait_impl
  "core::convert::From<openmls_traits::types::VerifiableCiphersuite, openmls_traits::types::Ciphersuite>"]
def openmls_traits.types.VerifiableCiphersuite.Insts.CoreConvertFromCiphersuite
    : core.convert.From openmls_traits.types.VerifiableCiphersuite openmls_traits.types.Ciphersuite := {
  «from» := openmls_traits.types.VerifiableCiphersuite.Insts.CoreConvertFromCiphersuite.from
}

/-! ## `String` and key wrappers used by the signature and HPKE code -/

/-- [alloc::string::{impl Add<&str> for String}::add]: concatenation (`Str` is the UTF-8 bytes). -/
def alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add (s : String) (t : Str) :
    RustM String :=
  ok (s ++ String.fromUTF8! ⟨(t.val.map fun b => b.val.toUInt8).toArray⟩)

/-- [openmls_traits::types::{impl Deref<[u8]> for HpkePrivateKey}::deref]: the bytes of the
    secret (`HpkePrivateKey` is a `SecretVLBytes`). -/
def openmls_traits.types.HpkePrivateKey.Insts.CoreOpsDerefDerefSliceU8.deref
    (k : openmls_traits.types.HpkePrivateKey) : RustM (Slice Std.U8) :=
  tls_codec.quic_vec.secret_bytes.SecretVLBytes.as_slice k

end openmls
