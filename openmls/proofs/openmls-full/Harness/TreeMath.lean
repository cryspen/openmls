/- The tree-math test vectors (`openmls/test_vectors/tree-math.json`, RFC 9420
test vectors), run on the extracted `treemath` functions. Same checks as the Rust
`kat_treemath::run_test_vector`. -/
import Lean.Data.Json
import Harness.Run
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls.binary_tree.array_representation.treemath

namespace Harness.TreeMath

/-- `Option<u32>` entries of the vector. -/
def optNats (j : Json) (key : String) : Except String (Array (Option Nat)) := do
  let arr ← (← j.getObjVal? key).getArr?
  arr.mapM fun v => if v.isNull then pure none else some <$> v.getNat?

def nodeWidth (n : Nat) : Nat := if n = 0 then 0 else 2 * (n - 1) + 1

/-- The tree index of a `TreeNodeIndex` (`TreeNodeIndex::u32`). -/
def tni (x : TreeNodeIndex) : Except String Nat := (·.val) <$> run (TreeNodeIndex.u32 x)

def runVector (o : Outcome) (j : Json) : Except String Outcome := do
  let nLeaves ← (← j.getObjVal? "n_leaves").getNat?
  let nNodes ← (← j.getObjVal? "n_nodes").getNat?
  let rootJ ← (← j.getObjVal? "root").getNat?
  let leftV ← optNats j "left"
  let rightV ← optNats j "right"
  let parentV ← optNats j "parent"
  let siblingV ← optNats j "sibling"
  let w := nodeWidth nLeaves
  let size ← run (TreeSize.new (u32 w))
  let mut o := o.check (nNodes == w) s!"n_leaves {nLeaves}: tree size {w} ≠ {nNodes}"
  let r ← tni (← run (root size))
  o := o.check (r == rootJ) s!"n_leaves {nLeaves}: root {r} ≠ {rootJ}"
  for i in [0:size.val] do
    let ti ← run (TreeNodeIndex.new (u32 i))
    let ctx := s!"n_leaves {nLeaves}, node {i}"
    match ti with
    | .Leaf _ =>
      o := o.check (leftV[i]! == none) s!"{ctx}: left"
      o := o.check (rightV[i]! == none) s!"{ctx}: right"
    | .Parent p =>
      let l ← tni (← run (left p))
      let rr ← tni (← run (right p))
      o := o.check (leftV[i]! == some l) s!"{ctx}: left {l} ≠ {leftV[i]!}"
      o := o.check (rightV[i]! == some rr) s!"{ctx}: right {rr} ≠ {rightV[i]!}"
    if i != r then
      let pa ← run (parent ti)
      let pai ← (·.val) <$> run (ParentNodeIndex.to_tree_index pa)
      o := o.check (parentV[i]! == some pai) s!"{ctx}: parent {pai} ≠ {parentV[i]!}"
      let s ← tni (← run (sibling ti))
      o := o.check (siblingV[i]! == some s) s!"{ctx}: sibling {s} ≠ {siblingV[i]!}"
  pure o

def main (path : String) : IO Bool := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let vs ← IO.ofExcept j.getArr?
  let mut o : Outcome := { label := "tree-math" }
  for v in vs do
    match runVector o v with
    | .ok o' => o := o'
    | .error e => o := o.check false s!"error: {e}"
  o.report

end Harness.TreeMath
