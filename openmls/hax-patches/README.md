# Source patches for the Lean extraction of openmls

The hax scenario `openmls-full` (workspace `hax.toml`, documented in
`../proofs/openmls-full/README.md`) extracts the `openmls` crate to Lean with
charon and aeneas. aeneas does not yet support some Rust patterns that openmls
uses (mostly around borrows inside loops, closures over mutable references and
trait objects). The 34 patches of this directory rewrite the affected functions
into equivalent code that aeneas translates.

They are **not** meant to be merged into openmls: hax copies the workspace to
`target/hax/patched/<hash>/`, applies the patches there with `git apply`, and
extracts from the copy. The working tree, `cargo build` and `cargo test` are
unaffected. Each patch should shrink or disappear as aeneas gains support for
the corresponding pattern.

    cargo hax extract openmls-full               # extraction from the patched copy
    cargo hax extract openmls-full --no-patches  # from the unpatched tree (aeneas fails on the
                                                 # functions listed below)
    cargo hax extract --dry-run                  # shows the `patches:` line of the scenario

## Behaviour

Every patch is a behaviour-preserving rewrite: same calls in the same order,
same results, same first error. The rationale at the top of each file (an
indented block, which `git apply` skips) names the aeneas limitation, the
functions changed and why the behaviour is the same. There are two observable
differences:

- 0015: one `log::trace!` message ("Deriving leaf node secrets") is emitted
  before, instead of after, a leaf node lookup that can only fail on an
  internal error (`LibraryError`). Logging only.
- 0033: the `ratchet_tree` extension stores the encoded tree as bytes (same
  wire format) and decodes it on demand. A malformed ratchet tree in the
  extension of a GroupInfo that is not part of a Welcome (external commits)
  is now rejected when the tree is used, with the new error variant
  `CreationFromExternalError::MalformedRatchetTree`, instead of when the
  GroupInfo message is decoded. Welcomes still fail with
  `GroupInfoError::Malformed` at the same place. The serde encoding of the
  extension changes too (bytes).

Two more are worth knowing when reading the extracted code: 0034 replaces
rayon's parallel iterators by the sequential iterators that openmls already
uses on wasm32 (same results; when several items fail, rayon returns an
arbitrary error, the sequential code the first), and 0018 turns four loops into
recursions over slice halves (same visiting order, logarithmic depth).

## Maintenance

Patches are plain `git diff` output (paths relative to the workspace root)
applied in the order of the `patches` list of the scenario; some build on
earlier ones. hax applies them without fuzz, so an upstream change touching a
patched region makes the extraction stop with the name of the patch. To update
them, `regen.sh` turns the list into a stack of commits and back:

    openmls/hax-patches/regen.sh stack ../hax-patches-stack    # one commit per patch, on HEAD
    # in ../hax-patches-stack: git rebase <new base>, git rebase -i, edit, ...
    openmls/hax-patches/regen.sh export ../hax-patches-stack [<new base>]

`export` rewrites the patch files of this directory from the commits (commit
body = rationale header); remove the scratch worktree with
`git worktree remove` afterwards. To check whether a patch is still needed
after a tool upgrade, leave it out (`--no-patches` plus `--patch` for the
others, see the hax manual) and look for aeneas errors.

## Patches

| Patch | Functions | Limitation avoided |
|-------|-----------|--------------------|
| 0001 sorted-iter-no-dyn | `AbDiff::raw_parents`/`raw_leaves`, `sorted_iter` | `Box<dyn Iterator>` over borrows |
| 0002 validate-key-uniqueness-loops | `PublicGroup::validate_key_uniqueness` | returns in nested loops |
| 0003 from-ratchet-tree-loops | `PublicGroup::from_ratchet_tree` | returns in nested loops |
| 0004 filter-proposals-loops | `ProposalQueue::filter_proposals` | breaks to outer loops |
| 0005 initialize-sender-ratchets-loops | `SecretTree::initialize_sender_ratchets` | breaks to outer loops |
| 0006 apply-proposals-loops | `PublicGroupDiff::apply_proposals` | breaks to outer loops |
| 0007 proposal-in-codec-no-double-ref | `Size`/`Serialize` of `ProposalIn` | nested borrows (`&&T`) |
| 0008 ratchet-mut-no-closure | `SecretTree` ratchet accessors | closure returning `&mut` |
| 0009 common-direct-path-loop | `treemath::common_direct_path` | join of shared loans over borrows |
| 0010 decrypt-path-check-loop | `TreeSyncDiff` path decryption check | join of shared loans over borrows |
| 0011 extension-type-closures | extension type checks | higher-ranked lifetime constraint |
| 0012 try-for-each-loops | `TryFrom<Extensions<AnyObject>>`, `from_ratchet_tree`, `validate_capabilities` | `Iterator::try_for_each` (excluded) |
| 0013 slice-find-loops | `find_by_type`, `find_encrypted_group_secret`, `ResumptionPskStore::get`, `decryption_key`, `verify_parent_hashes`, `finish_processed_welcome` | slice `Iter::find` (higher-ranked lifetime) |
| 0014 common-prefix-index-loops | `common_direct_path`, `treesync::diff::common_prefix` | join of two mutable loans over borrows |
| 0015 secret-tree-helpers | `SecretTree::initialize_sender_ratchets`, `prepare_decryption` | loop/branch joins |
| 0016 filtered-copath-resolutions-iter | `TreeSyncDiff::filtered_copath_resolutions` | nested borrows in loop state |
| 0017 proposal-type-support-no-loops | `PublicGroup::validate_proposal_type_support` | nested borrows in loop state, early return |
| 0018 treesync-diff-recursions | `TreeSyncDiff::resolution`, `verify_parent_hashes`, `find_owned_keypair`, `resolution_has_parent_hash` | loops over slices of borrows (loops become left-to-right divide-and-conquer recursions, logarithmic depth) |
| 0019 ab-diff-raw-iters-free-fns | `AbDiff::raw_parents`/`raw_leaves` (free functions) | impl lifetime as an unused closure region (loop joins in `rightmost_full_leaf`, `free_leaf_index`) |
| 0020 set-parent-hashes-index-loop | `TreeSyncDiff::set_parent_hashes` | loop fixed point over a zip of lazy iterators (same hash computation order) |
| 0021 external-commit-inline-proposals-move | `VerifiedExternalCommitBuilder::build_group` | closure capturing a reference by reference (nested borrows); now `move` |
| 0022 build-internal-welcome-group-info | `CommitBuilder<LoadedPsks>::build_internal` | joins fail in the huge symbolic state of `build_internal` ("Could not match the contexts"); the Welcome / GroupInfo construction moved into the free function `build_welcome_and_group_info` |
| 0023 build-internal-step-helpers | `CommitBuilder<LoadedPsks>::build_internal` | out of memory (> 60 GB) in the symbolic execution of `build_internal`; proposal validation, path computation and key schedule moved into the free functions `validate_commit_proposals`, `compute_commit_path`, `commit_key_schedule` |
| 0024 to-owned-clone | `Proposal::proposal_type`, `ComputePath` leaf node parameters, resumption PSK group id check (`validation.rs`) | blanket `ToOwned` impl on Clone values (now `clone` / copy) |
| 0025 rev-find-index-loops | `delete_past_epoch_secrets_*`, `RatchetTree::trimmed` | `iter().enumerate().rev().find(..)` / `rfind` (now backward index loops) |
| 0026 flatten-loops | `RatchetTree::nodes`, `RatchetTreeIn::nodes`, `validate_key_uniqueness`, `StagedCommit::credentials_to_verify` | `flatten` / `flat_map` (now `filter_map` / loops) |
| 0027 no-mut-closures | `AbDiff::shrink_tree`, `apply_ratchet_update` | closures taking `&mut` (`BTreeMap::retain`, `and_then` on `&mut`), `keys().filter().copied().collect()` chains (aeneas internal error; now loops) |
| 0028 mut-ref-results-match | `message_secrets_for_epoch_mut`, `DecryptedMessage::from_inbound_ciphertext`, `SecretTree::{initialize_sender_ratchets (2), prepare_decryption, apply_decryption_update, secret_for_encryption, delete_own_secret_for_generation, set_node (2)}`, `DecryptionRatchet::consume`, `DualUseRatchet::consume` | `?` / `ok_or` / `map_err` on Result/Option values holding `&mut` (now explicit `match`) |
| 0029 parent-mut-match | `AbDiff::parent_mut` | `Option::unwrap_or` on a `&mut` value (now explicit `match`) |
| 0030 commit-builder-concrete-impls | `CommitBuilder` impls (`new`, `replace_stage`, `take_stage`, `map_stage`, `load_psks`, `build*`, ...) | generic `G: BorrowMut<MlsGroup>` instantiated with `&mut MlsGroup` (no backward function; "expected a product type"); now `macro_rules!` impls for `&'a mut MlsGroup` and `MlsGroup`, `borrow()` replaced by `group_ref`/`group_mut` |
| 0031 commit-builder-no-lifetime | `CommitBuilder` (struct and impls), `branch`, `reinit`, `vc_emulation*`, `load_psks`, `create_group_info_with_extensions`, `build_internal`, `ExternalCommitBuilder::build_group`, `VerifiedExternalCommitBuilder::build_group`, `MlsGroup::recover_fork_by_readding` | aeneas "Unreachable" (ended borrow projection with loans) for a struct with its own region parameter holding a `&mut` through a type argument; "expected a product type" from `?` (`from_residual`) on `Result<CommitBuilder<.., &mut MlsGroup>, _>`; now `CommitBuilder<T, G>` without lifetime parameter / `PhantomData`, and the local macro `cb_try!` instead of `?` |
| 0032 commit-builder-callers-try | `BranchGroupBuilder::build_branch`, `ReInitGroupBuilder::build_reinit`, `MlsGroup::{swap_members, add_members_without_update, remove_members, commit_to_pending_proposals, update_group_context_extensions, self_update, self_update_with_new_signer, join_by_external_commit}`, `RebootBuilder::finish` | same as 0031 for the callers outside the `CommitBuilder` impls: "expected a product type" from `?` on `Result<CommitBuilder<.., &mut MlsGroup>, _>`; now `cb_try!` (`.await` and chain steps bound to locals first); `cb_try!` re-exported `pub(crate)` without the cfg gate |
| 0033 ratchet-tree-extension-bytes | `RatchetTreeExtension` (`new` now returns a `Result`, `ratchet_tree` decodes on demand and returns an owned `Result<RatchetTreeIn, _>`), `VerifiableGroupInfo::try_from_ciphertext`, the four ratchet-tree resolutions of the join paths, `ratchet_tree_extension_list`, `export_group_info_with_additional_extensions` | type cycle `Extension -> RatchetTreeExtension -> RatchetTreeIn -> NodeIn -> LeafNodeIn -> Extensions -> Extension`; the extension stores the encoded tree as `VLBytes` (same wire format); the new variant `CreationFromExternalError::MalformedRatchetTree` reports a tree that does not decode (see the observable difference above) |
| 0034 rayon-sequential | `TreeSyncDiff::encrypt_path`, `PlainUpdatePathNode::encrypt`, `ParentNode::derive_path` | rayon `par_iter` / `into_par_iter` (now the sequential `iter` / `into_iter`, as in the wasm32 path; the `rayon` dependency is removed) |
