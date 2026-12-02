/- Trust base of the proofs about `PublicGroup::validate_commit`: every hypothesis and axiom that
they use beyond the extracted code, with the reason why it is reasonable. One reviewable file;
`Verification/README.md` summarizes it.

Not imported by `Funs.lean` (only by `Verification/**` and by the comparator challenge, see the
end of this comment): editing it does not rebuild `Funs.lean`. `scripts/axiom_gate.py` runs
`#print axioms` on the top theorems and fails on any axiom that is not in
`scripts/axiom_allowlist.txt`.

Rules:
* a totality fact about a trait instance or a value is a `def … : Prop`, passed as a HYPOTHESIS of
  the theorems (never an axiom quantified over instances or unconstrained values: an arbitrary
  instance can violate it, and such an axiom would be inconsistent);
* an `axiom` only about an `opaque` constant of the extraction with concrete arguments, and only
  when a model satisfies it (so it is consistent); each says why and how to discharge it.

Items:
* T1 `CryptoHashTotal`: below (hypothesis of the `.pf` theorems). In the generated obligation of
  the hax contract of `validate_commit` it is the field `hash_total` of the instance hypothesis
  `openmls_traits.crypto.OpenMlsCrypto.Lawful` (hand edit of `Deps.lean`, see `DepsModels.lean`);
  `CryptoHashTotal.of_lawful` below.
* T2 logging off: not an axiom, a model: `log.max_level` and `log.STATIC_MAX_LEVEL` are `ok .Off`
  (`DepsModels.lean`, section `log`). Deviation from Rust: `STATIC_MAX_LEVEL` is `Trace` without the
  `max_level_*` features. Logging has no effect on the results, only on panic freedom of the
  formatting code, which the proofs therefore do not cover.
* T3 std models faithful (HashMap, HashSet, BTreeMap, BTreeSet, Peekable, iterators): executable
  `def`s in `MissingStdModels.lean` / `DepsModels.lean`; trusted by testing (`Harness/`), not by
  axioms.
* T4 clock: `SystemTime::now` is `std.time.SystemTime.clock`, an `opaque` constant value, never
  failing (`MissingStdModels.lean`, section time). `duration_since` may return `Err`; `as_secs` total.
* T5 global flags: `AtomicBool::{new,load}` model (`DepsModels.lean`): `load` returns the stored
  value.
* T6 cycle-broken clones: axioms below.
* T7 serialization totality, PER VALUE (hypotheses): `ProposalSerBounded`, `ProposalSerOn`,
  `CommitSerOn` below; in the hax contract of `validate_commit` it is the Rust spec function
  `spec_commit_serialize_bounded`. T7b (serializing a `HashReferenceInput` returns) is PROVED
  (`Verification/PanicFreedom/CodecHashRef.lean`), so it is not a hypothesis.
* T8 platform: `size_of`, `size_of_U16/U8`, `numBits = 64` are the axioms of TlsCodec
  (`TlsCodec/scripts/axiom_whitelist.txt`); accepted, they state a 64-bit target. Not redeclared.
* T9 `debug_assert!` semantics: not an axiom, an extraction configuration: `debug_assert!` is
  extracted as an assertion (a failing one is a panic), as in debug builds.
* T10 `Vec<u8>::cmp` is lexicographic: axiom `Vec.u8_cmp_lex` below.

Everything the top theorem `group.public_group.staged_commit.PublicGroup.validate_commit.pf`
(`Verification/PanicFreedom/Top.lean`) and the contract proof `validate_commit.spec.proof`
(`Verification/ValidateCommit.lean`) assume (their `#print axioms`: Lean core, the opaque TYPE
axioms of `Deps.lean`, `KeyPackage.clone_ok`, `LeafNode.clone_ok`, `Vec.u8_cmp_lex`):

| Kind       | Name                                  | Where                        | Why real inputs satisfy it              |
|------------|---------------------------------------|------------------------------|-----------------------------------------|
| hypothesis | `CryptoHashTotal inst crypto`         | T1, here                     | every real provider's `hash` returns    |
| hypothesis | `CommitSerOn mls_content`             | T7a, here                    | decoded proposals are < 2^30 bytes      |
| hypothesis | `PublicGroup.WF self`                 | `Verification/PanicFreedom/TreeWF.lean` | invariant of every tree openmls builds |
| axiom      | `KeyPackage.clone_ok`, `LeafNode.clone_ok` | T6, here                | identity is a model of the opaques      |
| axiom      | `Vec.u8_cmp_lex`                      | T10, here                    | lexicographic compare is a model        |
The T8 platform axioms are allowed but not used by them.
`scripts/axiom_allowlist.txt` lists exactly the axioms; `scripts/axiom_gate.py` checks them.

Other hypotheses, NOT of the top theorem (only of standalone `.pf` lemmas that `validate_commit`
does not reach outside serialization, which T7 covers): the codec size bounds `ExtDataLenLe`,
`*SizeOK`, `ProposalBodyLenOK` (`Verification/PanicFreedom/CodecSizeExt.lean`), the loop/iterator
invariants of the validation and tree lemmas (`Verification/PanicFreedom/*`, listed in
`scripts/pf_hypotheses.txt`).

A `module` (like the generated files), so that the comparator challenge (the generated
`Extraction/ProofObligations.lean`, a `module`) can import it: `scripts/setup.sh` adds the import,
so the trust-base axioms are part of the challenge's environment (`comparator.json`).
-/
module

public import OpenmlsFull.Extraction.Funs
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
namespace openmls

/-! ## T1: the crypto provider's `hash` returns -/

/-- T1. `OpenMlsCrypto::hash` of the instance `inst`, with the provider value `crypto`, returns
(`ok r`, where `r` may be an `Err`): it neither panics nor diverges, for any hash algorithm and
any input. The only crypto method that `validate_commit` calls (through `HashReference::new`, the `ProposalRef`).

A HYPOTHESIS of the top theorem, over the given instance and value: not an axiom, since an
arbitrary instance (an FFI provider, or a model whose `hash` fails) can violate it.
Discharge: per instance. For a Lean model instance it is provable; for the FFI instance of the
Harness it is trusted; Rust providers (RustCrypto, libcrux) are outside Lean. Also the field `hash_total` of
`OpenMlsCrypto.Lawful`, which implies it (`CryptoHashTotal.of_lawful`). -/
def CryptoHashTotal {T0 : Type _} (inst : openmls_traits.crypto.OpenMlsCrypto T0) (crypto : T0) : Prop :=
  ∀ (ht : openmls_traits.types.HashType) (data : Slice Std.U8), ∃ r, inst.hash crypto ht data = ok r

/-- The `Lawful` hypothesis of a generated spec gives T1 for every provider value. -/
theorem CryptoHashTotal.of_lawful {T0 : Type _} {inst : openmls_traits.crypto.OpenMlsCrypto T0}
    (h : openmls_traits.crypto.OpenMlsCrypto.Lawful T0 inst) (crypto : T0) :
    CryptoHashTotal inst crypto :=
  h.hash_total crypto

/-! ## T6: cycle-broken `clone` of three openmls types

The extraction breaks the call cycles through `Clone::clone` of `GroupContext`, `KeyPackage` and
`LeafNode` (they contain each other, directly or through `Vec`/`Option`) by making these three
functions `opaque` (`FunsExternal.lean`, `Stub.stub`). `Stub.stub` panics when run, but the kernel
sees an opaque constant of the right type, so any property is consistent as long as some total
function satisfies it. Rust's derived `clone` of these types is total and returns an equal value
(the proofs need no more: it never compares a clone with anything, it only needs `ok`), and the identity
function is such a model. Discharge: disappears once aeneas extracts these mutually recursive clones with real bodies. Only the clones of `KeyPackage`
and `LeafNode` are reached by `validate_commit`, so `GroupContext::clone` gets no axiom. -/

/-- T6a. `KeyPackage::clone x` returns `x`. Consistent: the constant is `opaque`; identity model. -/
axiom KeyPackage.clone_ok (x : key_packages.KeyPackage) :
  key_packages.KeyPackage.Insts.CoreCloneClone.clone x = ok x

/-- T6b. `LeafNode::clone x` returns `x`. Consistent: the constant is `opaque`; identity model. -/
axiom LeafNode.clone_ok (x : treesync.node.leaf_node.LeafNode) :
  treesync.node.leaf_node.LeafNode.Insts.CoreCloneClone.clone x = ok x

/-! ## T7: TLS serialization totality of the hashed values, per value

`validate_commit` serializes exactly two things (inventory of the callers of `tls_serialize*` outside codec impls):
* `Proposal`, in `messages.proposals.HashReference.from_raw_proposal`
  (`ProposalQueue::from_committed_proposals`: `ProposalRef = hash(label ++ serialize(proposal))`),
  through `Serialize.tls_serialize_detached.default`; this reaches the serializer of the whole
  `Proposal` type tree (KeyPackage, LeafNode, Extensions, Credential, Capabilities, ...);
* `HashReferenceInput {label, value}`, in `ciphersuite.hash_ref.HashReference.new`.
No function below `validate_commit` calls a `tls_serialized_len` (checked on the call graph), so the codec size
bounds of `Verification/PanicFreedom/CodecSizeExt.lean` are not needed by the top theorem.

The hypotheses are restricted to the values that the commit actually serializes. A statement over
ALL values of the types would be FALSE in the model: `Extension::tls_serialized_len` and
`Proposal::tls_serialized_len` add lengths with a plain `usize` `+`, which overflows on model
vectors of length close to 2^64, so a theorem assuming it would be vacuous.

Why real inputs satisfy them: the proposals of a commit come from TLS decoding of a message (or
from the application, through the same types); every TLS vector length is a QUIC varint
(< 2^30 for the lengths openmls accepts), so every sum of lengths stays far below `usize::MAX` and
a serialized proposal has at most 2^30 bytes. Discharge: per-impl `Serialize.Lawful` with a size
bound in the TlsCodec trait contracts. -/

/-- T7a, one value. Serializing the `Proposal` `p` returns, and an `Ok` output has at most 2^30
bytes (the bound lets `make_proposal_ref` hash `label ++ value` without overflow). -/
def ProposalSerBounded (p : messages.proposals.Proposal) : Prop :=
  ∃ r, tls_codec.Serialize.tls_serialize_detached.default
      messages.proposals.Proposal.Insts.Tls_codecSerialize p = ok r ∧
    ∀ v : alloc.vec.Vec Std.U8, r = core.result.Result.Ok v → (v : Slice Std.U8).val.length ≤ 2 ^ 30

/-- T7a for the inline proposals `ps` of a commit. -/
def ProposalSerOn (ps : List messages.proposals.ProposalOrRef) : Prop :=
  ∀ p, messages.proposals.ProposalOrRef.Proposal p ∈ ps → ProposalSerBounded p

/-- T7a for the commit carried by `mls_content` (if any): the hypothesis of the top theorem. -/
def CommitSerOn (mls_content : framing.mls_auth_content.AuthenticatedContent) : Prop :=
  ∀ c : messages.Commit, mls_content.content.body = framing.mls_content.FramedContentBody.Commit c →
    ProposalSerOn (c.proposals : Slice messages.proposals.ProposalOrRef).val

end openmls

/-! ## T10: `Ord::cmp` of `Vec<u8>` (`VLBytes`, `GroupId`, psk ids, ...) -/
namespace openmls

/-- Lexicographic comparison of two byte lists (Rust's `Ord for [u8]` / `Vec<u8>`). -/
def lexCmpU8 : List Std.U8 → List Std.U8 → core.cmp.Ordering
  | [], [] => core.cmp.Ordering.Equal
  | [], _ :: _ => core.cmp.Ordering.Less
  | _ :: _, [] => core.cmp.Ordering.Greater
  | x :: xs, y :: ys =>
    if x.val < y.val then core.cmp.Ordering.Less
    else if y.val < x.val then core.cmp.Ordering.Greater
    else lexCmpU8 xs ys

/-- T10. `<Vec<u8> as Ord>::cmp` returns the lexicographic comparison of the two byte lists.

Why: `alloc.vec.Vec.Insts.CoreCmpOrd.cmp` is an `opaque` constant of TlsCodec's
`MissingCoreModels.lean` (no body), so without a fact `VLBytes::cmp`, `GroupId::cmp` and every
derived `Ord`/`PartialOrd`/`PartialEq` reached by `validate_commit` that compares a `VLBytes` (`ExternalPsk`,
`PreSharedKeyId`, ...) cannot be shown panic free.
Consistent: stated only at the concrete instance `core.U8.Insts.CoreCmpOrd` (never quantified over
instances), and the executable function `fun a b => ok (lexCmpU8 a.val b.val)` is a model of the
opaque constant (which is otherwise unconstrained at this instance).
Discharge: give `Vec::cmp` a body in TlsCodec's `MissingCoreModels.lean` (the slice `Ord::cmp`
model, or this `lexCmpU8` loop); this axiom then becomes a lemma. -/
axiom Vec.u8_cmp_lex (a b : alloc.vec.Vec Std.U8) :
  alloc.vec.Vec.Insts.CoreCmpOrd.cmp core.U8.Insts.CoreCmpOrd a b =
    ok (lexCmpU8 (a : Slice Std.U8).val (b : Slice Std.U8).val)

end openmls
