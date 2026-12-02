# Verification of `PublicGroup::validate_commit`

This directory holds handwritten Lean proofs about the Lean extraction of openmls
(`../README.md` explains the extraction: hax, charon and aeneas turn the Rust crate into
`lean/OpenmlsFull/Extraction/*.lean`). It is a proof of concept: it shows, on
`PublicGroup::validate_commit` (`openmls/src/group/public_group/staged_commit.rs`), that the
validation checks of openmls can be stated as Rust contracts and proved against the extracted code.

## What is proved

The contract of `validate_commit` is written in Rust, with `hax_lib` attributes that only the hax
extraction sees (`#[cfg_attr(hax, ...)]`; normal builds are unchanged). The spec functions it
calls are `#[cfg(hax)]` functions next to it:

```rust
#[cfg_attr(hax, hax_lib::requires(
    self.treesync().tree().spec_well_formed() && spec_commit_serialize_bounded(mls_content)
))]
#[cfg_attr(hax, hax_lib::ensures(|result| !result.is_ok() || (
    // valn1201: the message is for the current epoch of the group
    mls_content.epoch() == self.group_context().epoch()
    // the message is a Commit
    && spec_is_commit(mls_content)
    // `External` and `NewMemberProposal` senders cannot commit
    && spec_sender_can_commit(mls_content.sender())
    // valn0405: an external commit has a path
    && spec_external_commit_has_path(mls_content)
    // valn0402: an external commit has at most one inline Remove proposal
    && spec_external_commit_at_most_one_remove(mls_content)
)))]
pub(crate) fn validate_commit<'a>(&self, mls_content: &'a AuthenticatedContent, crypto: &impl OpenMlsCrypto,
    lifetime_policy: LeafNodeLifetimePolicy) -> Result<(&'a Commit, ProposalQueue, LeafNodeIndex), StageCommitError>
```

aeneas turns it into the Lean obligation `validate_commit.spec.proof`, a total-correctness
triple: under the precondition, `validate_commit` returns (no panic, no arithmetic overflow, no
out-of-bounds access, no failing `debug_assert!`, and it terminates), with an `Ok` or an `Err`,
and the postcondition holds. So two things are proved:

1. **Panic freedom** of `validate_commit` and of everything it calls (about 530 functions:
   proposal queue construction, proposal hashing and serialization, tree lookups, all the
   `validate_*` helpers), for any commit, sender and lifetime policy.
2. **Functional correctness of the stateless checks**: if the commit is accepted, it passed each
   check that only depends on the message and the group's epoch:

| Check | ID | Rust spec function |
|---|---|---|
| the message is for the group's current epoch | [valn1201](https://validation.openmls.tech/#valn1201) | `epoch() == group_context().epoch()` |
| the content is a Commit | | `spec_is_commit` |
| the sender may commit: a member or a new member (`External` and `NewMemberProposal` senders only propose, RFC 9420 Section 6.1) | | `spec_sender_can_commit` |
| an external commit has a path | [valn0405](https://validation.openmls.tech/#valn0405) | `spec_external_commit_has_path` |
| an external commit has at most one inline Remove proposal | [valn0402](https://validation.openmls.tech/#valn0402) | `spec_external_commit_at_most_one_remove` |

The spec functions are written naively, to be read against the RFC and the validation
catalogue, not against the implementation (a `matches!`, or one loop with a flag). The proof
connects them to what the code does (an iterator `filter(..).count()`, a derived `PartialEq`,
nested `match`es).

Note on valn0402: the code counts the inline *Remove* proposals (which is what RFC 9420
Section 12.4.3.2 bounds) but reports `MultipleExternalInitProposals`; the proved property is the
one the code checks. The bound on ExternalInit proposals is checked later, on the proposal
queue (ValSem241, below).

## Files

| File | Content |
|---|---|
| `ProofObligations.lean` | root of the proofs (imported by `OpenmlsFull.lean`) |
| `ValidateCommit.lean` | the obligation `validate_commit.spec.proof`, from the two theorems below |
| `ValidateCommitChecks.lean` | functional theorem `validate_commit.checks` (Lean form of the checks) |
| `PanicFreedom/Top.lean` | panic-freedom theorem `validate_commit.pf` |
| `PanicFreedom/*.lean` | panic freedom of every function `validate_commit` reaches, by area: data types (`Data*`), TLS codec sizes (`Codec*`), proposals and the proposal queue (`Proposals*`), the ratchet tree (`Tree*`, `TreeWF.lean`: tree well-formedness), validation functions (`Validation*`) |
| `Std/*.lean` | reusable specs of std / core items: iterators (`Yields`: an iterator yields exactly a list), adapters and consumers, `Vec`, `Option`, `Result`, comparisons, the HashMap / HashSet / BTree models |
| `Gen/Trivial.lean` | generated (`scripts/gen_trivial_specs.py`): specs of the one-line functions (accessors, constants) |
| `Treemath.lean`, `TreemathLoops.lean`, `ABinaryTree.lean` | contracts of `binary_tree/array_representation/{treemath,tree}.rs` (index arithmetic) |
| `HaxLemmas.lean` | generic lemmas about hax contracts, from the aeneas hax tests |

Each panic-freedom lemma `f.pf` has the statement generated by `scripts/gen_pf_statements.py`
(`⦃ True ⦄ f args ⦃ ⇓ _ => True ⦄`, plus reviewed hypotheses listed in
`scripts/pf_hypotheses.txt`); this is what makes the proof modular: `hax_mvcgen` uses the lemmas
of the callees as specs.

## Trust base

Everything the proof of `validate_commit.spec.proof` assumes beyond the extracted code is in
`../Assumptions/TrustBase.lean` (one file, with the reason for each item):

- **Precondition, ratchet tree well formed** (`spec_well_formed`): at most `MAX_TREE_SIZE` nodes
  and one more leaf than parent nodes. An invariant of every tree openmls builds; it rules out
  the index overflows of the tree code.
- **Precondition, bounded proposals** (`spec_commit_serialize_bounded`): each inline proposal
  serializes to at most 2^30 bytes. Proposals are decoded from TLS vectors, whose lengths are
  bounded the same way; the bound keeps the length sums of the codec from overflowing. In the
  model, `Vec` lengths are unbounded, so without it the statement would be false.
- **Hypothesis on the crypto provider**: its `hash` returns (no panic). It is the field
  `hash_total` of `OpenMlsCrypto.Lawful`, the instance hypothesis that the generated obligation
  takes for the generic `crypto: &impl OpenMlsCrypto`.
- **Three axioms**, each about an `opaque` constant of the extraction and satisfied by a model
  (so they are consistent): `KeyPackage.clone_ok`, `LeafNode.clone_ok` (aeneas makes these two
  mutually recursive `clone`s opaque; the identity is a model of the derived `Clone`), and
  `Vec.u8_cmp_lex` (`Vec<u8>::cmp` is lexicographic; the core models leave it opaque).
- **Models** (executable Lean definitions, not axioms; trusted by testing against the openmls
  test vectors, `../Harness/`): HashMap / HashSet / BTreeMap / BTreeSet / iterators of std,
  logging switched off (`log::max_level()` is `Off`), the clock (`SystemTime::now` is an
  arbitrary value, which is what the code must cope with).
- **Configuration**: `debug_assert!` is checked (debug semantics); a 64-bit target (the
  platform axioms of the TlsCodec library, allowed but not used here).

## How it is checked

After an extraction (`../scripts/README.md` has the workflow) and `lake build` in `../lean`:

    python3 scripts/check_statements.py     # each .spec.proof states exactly the generated obligation
    python3 scripts/gen_pf_statements.py    # regenerate Extraction/PanicFreedom.lean
    python3 scripts/check_pf_statements.py  # each .pf lemma states exactly its generated statement
    python3 scripts/axiom_gate.py           # #print axioms of the top theorems vs scripts/axiom_allowlist.txt
    cd lean && lake comparator              # kernel replay against the generated challenge

`lake comparator` is the strongest check: it compares, for each theorem of `../comparator.json`,
the statement proved in the solution (`OpenmlsFull.Verification.ProofObligations`) with the one
of the challenge (the generated `Extraction/ProofObligations.lean`, where every obligation is
`sorry`, plus the trust-base axioms), allows only the listed axioms, and replays the proofs in
the kernel. It needs `bwrap`; where nested namespaces are unavailable (containers),
`lake comparator --inadvisably-no-sandbox` runs without the sandbox.

## Extending the method to all the checks of `validate_commit`

Each check becomes one more conjunct of the `ensures`, with a naive spec function, and one more
case of the functional theorem. The panic-freedom proof is reused as is: the functional theorem
reruns its proof script with the new postcondition, and the work is in the facts the
postcondition needs. What each check needs:

| Check | IDs | Status | Needs | Effort |
|---|---|---|---|---|
| epoch | valn1201 | proved | | |
| content is a Commit; sender kind | | proved | | |
| external commit: path present | valn0405 | proved | | |
| external commit: at most one inline Remove | valn0402 | proved | | |
| external commit: path leaf supports the group context extensions; same for every path | valn1210 | next | a functional spec of `Capabilities::contains_extensions` (it is panic-free already) | small |
| member commit: no ExternalInit | valn0310 | next, stateless on the inline proposals | the proposal queue contains every inline proposal: a functional spec of `ProposalQueue::from_committed_proposals` (its loop over the commit, `ProposalQueue::add`, the HashMap model) | medium |
| external commit: exactly one ExternalInit, inline proposals in the allowlist | ValSem240-242, valn0401, valn0404 | next, stateless on the inline proposals | the same queue spec, plus: the queued proposals other than the inline ones are referenced SelfRemoves (valn0406) | medium |
| commit does not remove the committer; no duplicate PSK ids | valn0303, valn0307 | next, stateless on the inline proposals | the same queue spec (these checks are inside the queue construction) | medium |
| external commit: references only SelfRemove proposals of the store | valn0406 | stated next, not stateless | the proposal store as an input of the spec (proposal references are hashes: the spec quantifies over the store) | medium |
| ReInit alone and not a downgrade | valn0309, valn0901 | next | queue spec; group context version | medium |
| path leaf node valid | valn1207 | next | functional spec of `validate_leaf_node` (lifetime with the clock model, capabilities, signature key and encryption key uniqueness in the tree) | large |
| key uniqueness, add / update / remove proposals, capabilities, proposal type support, GCE proposals, PSK proposals | ValSem101-113, ValSem208-209, ValSem401-403 | next | set-level specs over the tree and the queue: the HashSet / HashMap models (`Std/Collections.lean`) and tree invariants | large (each is a loop over the tree or the queue with set membership) |
| sender index of an external commit | | next | functional spec of `leftmost_free_index` | medium |

"Stateless" means: about the message and the group's epoch only. The checks marked "stateless on
the inline proposals" are stated on the inline proposals of the message, but the code performs
them on the proposal queue, which also contains the proposals the commit references from the
proposal store; proving them is what the queue spec is for.

## Limitations

- The theorems are about the Lean extraction. Its faithfulness relies on hax, charon and aeneas
  (the forks used are pinned in `../README.md`) and on the source patches of
  `openmls/hax-patches/`, which rewrite constructs aeneas does not support (each patch is
  behavior preserving and documented there).
- Panic freedom is relative to the trust base above; in particular the std models are tested,
  not proved, and logging is assumed off (the formatting code behind `log!` is not covered).
- Only `validate_commit` is covered; `stage_commit` (applying the proposals, the path, the key
  schedule) is not.
- `ABinaryTree::from_components` has a contract whose obligation is false in the model (`len() +
  len()` can overflow for very long vectors); it is left as `sorry` and excluded from the
  comparator check (`ABinaryTree.lean` explains it).
