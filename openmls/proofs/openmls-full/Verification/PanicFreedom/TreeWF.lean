/- Well-formedness of the ratchet tree, as needed by the panic-freedom proof of `validate_commit`.

`TreeSync.WF` / `PublicGroup.WF` are the (only) tree preconditions of the panic-freedom theorems
of `validate_commit.pf` and the tree functions it reaches. Other files use the projections below:
extend the predicates only by adding conjuncts.

What the proofs need from the tree (read-only):
- `ABinaryTree::tree_size` (called by `TreeSync::is_leaf_in_tree` and `AbDiff::from`, hence by
  `TreeSync::free_leaf_index` / `PublicGroup::leftmost_free_index`) has the hax contract
  `leaf_nodes.len() + parent_nodes.len() <= MAX_TREE_SIZE` (`tree_size.pre`); it then computes
  `TreeSize::new(n as u32)`, whose contract is `n < 2^31` (implied).
- The leaf iterations (`ABinaryTree::leaves`, `full_leaves`, `full_leaf_members`, the
  `SortedIter` of `free_leaf_index`) enumerate `leaf_nodes` with a `usize` counter, cast it to `u32`
  and count the leaves in a `u32`: the bound above (≤ 2^30 − 1 nodes) rules out every overflow.
- Leaf / parent lookups (`leaf`, `leaf_by_index`, `parent`) use `get(..).unwrap_or(default)`
  and need nothing; treemath index checks (`is_node_in_tree`, `*.valid`) are total.

`leaf_nodes.len() = parent_nodes.len() + 1` is not needed by the current proofs; it is included
because it is the other half of the constructors' invariant (a non-empty tree with 2n+1 nodes,
leaves at even positions) and lets callers relate `tree_size` to the leaf count.
The trees need NOT be full (2^k − 1 nodes): `ABinaryTree::new` accepts any odd number of nodes, and
`tree_size` rounds up with `TreeSize::new`. So the 2^k − 1 shape of the treemath contracts is a
property of `tree_size`'s result (`TreeSize.new`), not of the vectors.

Why every real group satisfies it (openmls `binary_tree/array_representation/tree.rs`):
- `ABinaryTree::new(nodes)` returns `OutOfRange` if `nodes.len() > MAX_TREE_SIZE`,
  `InvalidNumberOfNodes` if `nodes.len()` is even, and `WrongNodeType` unless leaves are at even and
  parents at odd positions: so leaves = parents + 1 and leaves + parents ≤ MAX_TREE_SIZE.
- `ABinaryTree::from_components(leaves, parents)` checks exactly the two conjuncts.
- `ABinaryTree::merge_diff` resizes to `tree_size.leaf_count()` / `parent_count()` of the staged
  diff, whose size is a `TreeSize` (2^k − 1 ≤ MAX_TREE_SIZE: `AbDiff::grow_tree` refuses to grow
  past `MAX_TREE_SIZE / 2`): leaves = 2^(k−1) = parents + 1, total = 2^k − 1 ≤ MAX_TREE_SIZE.
- No other code writes `leaf_nodes` / `parent_nodes` (private fields). `TreeSync` (`new`,
  `from_ratchet_tree`, `merge_diff`) and hence `PublicGroup` only build trees through these.
The `MAX_TREE_SIZE` constant is `2^30 − 1 = 1073741823` (`MAX_TREE_SIZE_eq`). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
set_option linter.ambiguousOpen false
set_option mvcgen.warning false
namespace openmls

/-- `MAX_TREE_SIZE` (`treemath.rs`): 2^30 − 1. -/
abbrev MAX_TREE_SIZE_val : Nat := 1073741823

/-- Read-only well-formedness of an array-represented binary tree: at most `MAX_TREE_SIZE`
nodes, one more leaf than parents (the invariant established by `ABinaryTree::new`,
`from_components` and `merge_diff`, see the file header). -/
def ABinaryTree.WF {L P1 : Type _} (t : binary_tree.array_representation.tree.ABinaryTree L P1) :
    Prop :=
  t.leaf_nodes.length + t.parent_nodes.length ≤ MAX_TREE_SIZE_val ∧
  t.leaf_nodes.length = t.parent_nodes.length + 1

/-- Read-only well-formedness of a `TreeSync`: its tree is `ABinaryTree.WF`. -/
def TreeSync.WF (ts : treesync.TreeSync) : Prop := ABinaryTree.WF ts.tree

/-- Read-only well-formedness of a `PublicGroup`: its `TreeSync` is `TreeSync.WF`. -/
def PublicGroup.WF (pg : group.public_group.PublicGroup) : Prop := TreeSync.WF pg.treesync

/-! ### Projections (stable API) -/

theorem ABinaryTree.WF.size_le {L P1 : Type _}
    {t : binary_tree.array_representation.tree.ABinaryTree L P1} (h : ABinaryTree.WF t) :
    t.leaf_nodes.length + t.parent_nodes.length ≤ MAX_TREE_SIZE_val := h.1

theorem ABinaryTree.WF.leaves_eq {L P1 : Type _}
    {t : binary_tree.array_representation.tree.ABinaryTree L P1} (h : ABinaryTree.WF t) :
    t.leaf_nodes.length = t.parent_nodes.length + 1 := h.2

theorem ABinaryTree.WF.leaves_le {L P1 : Type _}
    {t : binary_tree.array_representation.tree.ABinaryTree L P1} (h : ABinaryTree.WF t) :
    t.leaf_nodes.length ≤ 536870912 := by
  have := h.1; have := h.2; simp only [MAX_TREE_SIZE_val] at *; omega

theorem TreeSync.WF.tree {ts : treesync.TreeSync} (h : TreeSync.WF ts) : ABinaryTree.WF ts.tree := h

theorem PublicGroup.WF.treesync {pg : group.public_group.PublicGroup} (h : PublicGroup.WF pg) :
    TreeSync.WF pg.treesync := h

end openmls
