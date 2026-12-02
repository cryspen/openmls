/- Oracle for the executable std models of `Assumptions/{MissingStdModels,DepsModels}.lean`:
each model is run on small inputs and compared with the result std gives.
Usage (from `lean/`): `lake env lean --run Harness/ModelsTest.lean`; exit code 0 iff all pass.
Imports the assumptions only (not `Funs.lean`), so it is fast. -/
import OpenmlsFull.Assumptions.DepsModels
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open openmls

namespace Harness.ModelsTest

/-- Value of a terminating computation (a failure or divergence is `none`). -/
def val? {α : Type} (x : RustM α) : Option α :=
  match RustM.match x with
  | .ok a => some a
  | _ => none

/-! ### Instances on `Nat` / `String` -/

def eqNat : core.cmp.Eq Nat :=
  { PartialEqInst := { eq := fun a b => ok (a == b), ne := fun a b => ok (a != b) } }

def hashNat : core.hash.Hash Nat := { hash := fun _ _ h => ok h }

def bh := std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher

def ordNat : core.cmp.Ord Nat := {
  EqInst := eqNat
  PartialOrdInst := {
    PartialEqInst := eqNat.PartialEqInst
    partial_cmp := fun a b => ok (some (natOrdering a b))
    lt := fun a b => ok (decide (a < b)), le := fun a b => ok (decide (a ≤ b))
    gt := fun a b => ok (decide (a > b)), ge := fun a b => ok (decide (a ≥ b)) }
  cmp := fun a b => ok (natOrdering a b) }

/-- Iterator over a list (`next` pops the head). -/
def listIter (α : Type) : core.iter.traits.iterator.Iterator (List α) α := {
  next := fun l => match l with
    | [] => ok (core.option.Option.None, [])
    | x :: xs => ok (core.option.Option.Some x, xs) }

def listIntoIter (α : Type) : core.iter.traits.collect.IntoIterator (List α) α (List α) :=
  { iteratorIteratorInst := listIter α, into_iter := fun l => ok l }

abbrev M := std.collections.hash.map.HashMap Nat String std.hash.random.RandomState alloc.alloc.Global

def hm0 : RustM M := std.collections.hash.map.HashMapKVRandomStateGlobal.new Nat String

/-- `HashMap::get` at `Q = K = Nat`. -/
def hmGet (m : M) (k : Nat) : RustM (Option String) :=
  std.collections.hash.map.HashMap.get eqNat hashNat bh (core.borrow.Borrow.Blanket Nat) hashNat
    eqNat m k

def hmIns (m : M) (k : Nat) (v : String) : RustM (Option String × M) :=
  std.collections.hash.map.HashMap.insert eqNat hashNat bh m k v

def hmEntries (m : M) : List (Nat × String) := m.entries

/-! ### Tests -/

def tHashMap : RustM Bool := do
  let m0 ← hm0
  let d ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default Nat String
    ⟨ok std.hash.random.RandomState.mk⟩
  let g0 ← hmGet m0 1
  let (o1, m1) ← hmIns m0 1 "a"
  let (o2, m2) ← hmIns m1 2 "b"
  let (o3, m3) ← hmIns m2 1 "c"
  let g1 ← hmGet m3 1
  let g2 ← hmGet m3 2
  let g3 ← hmGet m3 3
  ok (d.entries.isEmpty && g0 == none && o1 == none && o2 == none && o3 == some "a" &&
    g1 == some "c" && g2 == some "b" && g3 == none &&
    hmEntries m3 == [(1, "c"), (2, "b")])

def tHashMapEntry : RustM Bool := do
  let m0 ← hm0
  let (_, m1) ← hmIns m0 1 "a"
  let (_, m2) ← hmIns m1 2 "b"
  -- occupied: read, replace the value, put back
  let (e, back) ← std.collections.hash.map.HashMap.entry eqNat hashNat bh m2 2
  let ok1 ← match e with
    | .Occupied oe => do
      let v ← std.collections.hash.map.OccupiedEntry.get oe
      let (old, oe1, ib) ← std.collections.hash.map.OccupiedEntry.insert oe "z"
      let oe2 := ib oe1
      let m := back (.Occupied oe2)
      ok (v == "b" && old == "b" && hmEntries m == [(1, "a"), (2, "z")])
    | .Vacant _ => ok false
  -- vacant, inserted through the entry
  let (e, back) ← std.collections.hash.map.HashMap.entry eqNat hashNat bh m2 5
  let ok2 ← match e with
    | .Vacant ve => do
      let (v, ib) ← std.collections.hash.map.VacantEntry.insert ve "v"
      let ve1 := ib v
      let m := back (.Vacant ve1)
      ok (v == "v" && hmEntries m == [(1, "a"), (2, "b"), (5, "v")])
    | .Occupied _ => ok false
  -- vacant, left alone: the map is unchanged
  let (e, back) ← std.collections.hash.map.HashMap.entry eqNat hashNat bh m2 5
  let ok3 := hmEntries (back e) == [(1, "a"), (2, "b")]
  ok (ok1 && ok2 && ok3)

abbrev HS := std.collections.hash.set.HashSet Nat std.hash.random.RandomState alloc.alloc.Global

def hsOf (l : List Nat) : RustM HS :=
  std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter
    eqNat hashNat bh ⟨ok std.hash.random.RandomState.mk⟩ (listIntoIter Nat) l

def tHashSet : RustM Bool := do
  let s ← hsOf [3, 1, 3, 2, 1]
  let e ← hsOf []
  let t ← hsOf [2, 5, 3]
  let i ← std.collections.hash.set.HashSet.intersection eqNat hashNat bh s t
  let nx := std.collections.hash.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
    eqNat hashNat bh
  let (a, i) ← nx i
  let (b, i) ← nx i
  let (c, _) ← nx i
  ok (s.elems == [3, 1, 2] && e.elems.isEmpty && i.items.isEmpty &&
    a == some 3 && b == some 2 && c == none)

def tBTreeMap : RustM Bool := do
  let m0 ← alloc.collections.btree.map.BTreeMapKVGlobal.new Nat String
  let it0 ← alloc.collections.btree.map.BTreeMap.iter alloc.alloc.Global.Insts.CoreAllocAllocatorClone m0
  let (n0, _) ← alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it0
  let m : alloc.collections.btree.map.BTreeMap Nat String alloc.alloc.Global := ⟨[(1, "a"), (2, "b")]⟩
  let it ← alloc.collections.btree.map.BTreeMap.iter alloc.alloc.Global.Insts.CoreAllocAllocatorClone m
  let nx := alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
  let (a, it) ← nx it
  let (b, it) ← nx it
  let (c, _) ← nx it
  ok (n0 matches core.option.Option.None &&
    (a matches core.option.Option.Some (1, "a")) && (b matches core.option.Option.Some (2, "b")) &&
    (c matches core.option.Option.None))

def tBTreeSet : RustM Bool := do
  let ac := alloc.alloc.Global.Insts.CoreAllocAllocatorClone
  let s0 ← alloc.collections.btree.set.BTreeSetTGlobal.new Nat
  let (b1, s1) ← alloc.collections.btree.set.BTreeSet.insert ac ordNat s0 5
  let (b2, s2) ← alloc.collections.btree.set.BTreeSet.insert ac ordNat s1 1
  let (b3, s3) ← alloc.collections.btree.set.BTreeSet.insert ac ordNat s2 3
  let (b4, s4) ← alloc.collections.btree.set.BTreeSet.insert ac ordNat s3 3
  let c3 ← alloc.collections.btree.set.BTreeSet.contains ac (core.borrow.Borrow.Blanket Nat) ordNat ordNat s4 3
  let c4 ← alloc.collections.btree.set.BTreeSet.contains ac (core.borrow.Borrow.Blanket Nat) ordNat ordNat s4 4
  ok (b1 && b2 && b3 && !b4 && s4.elems == [1, 3, 5] && c3 && !c4 && s0.elems.isEmpty)

def tPeekable : RustM Bool := do
  let inst := listIter Nat
  let p ← core.iter.traits.iterator.Iterator.peekable inst [1, 2]
  let (a, p) ← core.iter.adapters.peekable.Peekable.peek inst p
  let (b, p) ← core.iter.adapters.peekable.Peekable.peek inst p
  let nx := core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next inst
  let (c, p) ← nx p
  let (d, p) ← nx p
  let (e, p) ← core.iter.adapters.peekable.Peekable.peek inst p
  let (f, _) ← nx p
  ok (a == some 1 && b == some 1 && (c matches core.option.Option.Some 1) &&
    (d matches core.option.Option.Some 2) && e == none && (f matches core.option.Option.None))

/-- `FnMut` closure model: a pure function, no state. -/
def fnMut {A B : Type} (f : A → B) : core.ops.function.FnMut Unit A B :=
  { FnOnceInst := { call_once := fun _ a => ok (f a) }, call_mut := fun u a => ok (f a, u) }

def tAdapters : RustM Bool := do
  -- cloned / copied / once
  let cl ← core.iter.traits.iterator.Iterator.cloned.default (listIter Nat)
    (core.clone.BuiltinClone Nat) (listIter Nat) [7, 8]
  let (c1, _) ← core.iter.adapters.cloned.Cloned.Insts.CoreIterTraitsIteratorIterator.next
    (listIter Nat) (core.clone.BuiltinClone Nat) cl
  let cp ← core.iter.traits.iterator.Iterator.copied.default (listIter Nat)
    (core.marker.BuiltinCopy Nat) (listIter Nat) [9]
  let (p1, cp) ← core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next
    (listIter Nat) (core.marker.BuiltinCopy Nat) cp
  let (p2, _) ← core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next
    (listIter Nat) (core.marker.BuiltinCopy Nat) cp
  let o ← core.iter.sources.once.once 4
  let (o1, o) ← core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next o
  let (o2, _) ← core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next o
  -- Filter::fold: sum of the even numbers of 1..6
  let flt ← core.iter.adapters.filter.Filter.new [1, 2, 3, 4, 5, 6] ()
  let s ← core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.fold (listIter Nat)
    (fnMut (fun (x : Nat) => x % 2 == 0)) (fnMut (fun (p : Nat × Nat) => p.1 + p.2)) flt 0 ()
  ok ((c1 matches core.option.Option.Some 7) && (p1 matches core.option.Option.Some 9) &&
    (p2 matches core.option.Option.None) && (o1 matches core.option.Option.Some 4) &&
    (o2 matches core.option.Option.None) && s == 12)

def tSlice : RustM Bool := do
  let sl : Slice Nat := Slice.from [2, 4, 6] (by scalar_tac)
  let sl' : Slice Nat := Slice.from [2, 3] (by scalar_tac)
  let it ← core.slice.Slice.iter sl
  let it' ← core.slice.Slice.iter sl'
  let (a, _) ← core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
    (fnMut (fun (x : Nat) => x % 2 == 0)) it ()
  let (b, _) ← core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
    (fnMut (fun (x : Nat) => x % 2 == 0)) it' ()
  let v ← alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from (core.clone.BuiltinClone Nat) sl
  let s ← alloc.string.ToString.Blanket.to_string (T := Nat) ⟨fun _ f => ok (.Ok (), f)⟩ 3
  ok (a && !b && v.val == [2, 4, 6] && s == "")

def tTime : RustM Bool := do
  let now ← std.time.SystemTime.now
  let ep ← std.time.UNIX_EPOCH
  let d0 ← std.time.SystemTime.duration_since now now
  let t5 : std.time.SystemTime := ⟨5000000000⟩
  let t2 : std.time.SystemTime := ⟨2000000000⟩
  let d1 ← std.time.SystemTime.duration_since t5 t2
  let d2 ← std.time.SystemTime.duration_since t2 t5
  let s1 ← match d1 with
    | .Ok d => core.time.Duration.as_secs d
    | .Err _ => ok 99#u64
  let lt ← core.time.Duration.Insts.CoreCmpPartialOrdDuration.lt ⟨1⟩ ⟨2⟩
  let ltS ← std.time.SystemTime.Insts.CoreCmpPartialOrdSystemTime.lt ep t5
  let atm ← core.sync.atomic.AtomicBoolAlign1U8.new true
  let l ← core.sync.atomic.AtomicBoolAlign1U8.load atm core.sync.atomic.Ordering.Relaxed
  ok ((d0 matches core.result.Result.Ok _) && (d1 matches core.result.Result.Ok _) &&
    (d2 matches core.result.Result.Err _) && s1.val == 3 && lt && ltS && l)

def tests : List (String × RustM Bool) := [
  ("HashMap get/insert/default", tHashMap), ("HashMap entry", tHashMapEntry),
  ("HashSet from_iter/intersection", tHashSet), ("BTreeMap iter", tBTreeMap),
  ("BTreeSet insert/contains", tBTreeSet), ("Peekable", tPeekable),
  ("cloned/copied/once/Filter::fold", tAdapters), ("slice all/Vec::from/to_string", tSlice),
  ("time/atomic", tTime)]

end Harness.ModelsTest

def main : IO UInt32 := do
  let mut bad := 0
  for (n, t) in Harness.ModelsTest.tests do
    if Harness.ModelsTest.val? t == some true then IO.println s!"PASS {n}"
    else do IO.println s!"FAIL {n}"; bad := bad + 1
  IO.println s!"{Harness.ModelsTest.tests.length - bad} / {Harness.ModelsTest.tests.length} model tests pass"
  pure (if bad == 0 then 1 - 1 else 1)
