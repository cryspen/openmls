/- Handwritten proofs about the extracted definitions (imported by the root
module `OpenmlsFull`, so `lake build` checks them).

hax creates this file once and never modifies anything under `Verification/`.
The proofs state exactly the generated obligations of
`Extraction/ProofObligations.lean` (checked by `scripts/check_statements.py`).

Panic freedom of the tree math (contracts in `treemath.rs` and `tree.rs`):
- `Treemath`: the straight-line tree math functions.
- `TreemathLoops`: `direct_path`, `lowest_common_ancestor`, `common_direct_path`.
- `ABinaryTree`: `new`, `from_components` (sorry: false in the model, see there),
  `tree_size`, `leaf_by_index`.
Shared tactics and lemmas: `HaxLemmas`. `trailing_ones` spec: `Assumptions/CoreSpecs.lean`.

`PublicGroup::validate_commit` (`README.md`): panic freedom in `PanicFreedom/` (umbrella
`PanicFreedom.lean`, top theorem `validate_commit.pf` in `PanicFreedom/Top.lean`), functional
correctness of the stateless checks in `ValidateCommitChecks.lean`; `ValidateCommit.lean` proves
the obligation of the hax contract from both. Trust base: `Assumptions/TrustBase.lean`.

Checked against the generated statements by `lake comparator` (`../comparator.json`,
`scripts/README.md`); this module must not import `Extraction/ProofObligations.lean`. -/
import OpenmlsFull.Verification.Treemath
import OpenmlsFull.Verification.TreemathLoops
import OpenmlsFull.Verification.ABinaryTree
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom
import OpenmlsFull.Verification.ValidateCommit
