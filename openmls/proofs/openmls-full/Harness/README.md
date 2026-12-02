# Running the openmls test vectors on the extracted Lean code

The extracted Lean definitions are executable: this harness runs them, in the
Lean interpreter, on the JSON test vectors of `openmls/test_vectors/` and
checks the same values as the Rust KAT runners. A pass means that the
extracted code (types, codecs, key schedule, secret tree, ...) computes the
same bytes as openmls on these inputs.

The Rust KAT runners are test code (`cfg(test)` / `test-utils`) and are not
extracted, so each vector has a Lean driver that follows the Rust runner and
calls the extracted functions.

## Results

| Vector | Driver | Checks |
|---|---|---|
| `tree-math.json` | `TreeMath.lean` | 8144 / 8144 |
| `deserialization.json` | `Deserialization.lean` | 13 / 13 elements; the 2^30 - 1 element is skipped (the Rust test allocates 1 GiB) |
| `messages.json` | `Messages.lean` | 4200 / 4200 |
| `secret-tree.json` | `SecretTree.lean` | 1002 |
| `key-schedule.json` | `KeySchedule.lean` | 210 |
| `psk_secret.json` | `PskSecret.lean`, `PskStorage.lean` | 30 |
| `transcript-hashes.json` | `TranscriptHashes.lean` | 1200 |
| `crypto-basics.json` | `CryptoBasics.lean` | 24 |
| `welcome.json` | `Welcome.lean` | 18 |

As in the Rust runners with `openmls_rust_crypto`, the elements of
ciphersuites 4-7 are skipped (the provider does not support them): the
vectors with crypto are checked on ciphersuites 1-3. All nine vectors run in
about two minutes (most of it in `messages`).

## How to run

After the steps of `../README.md` (extraction, `scripts/setup.sh`,
`lake exe cache get`, `scripts/patch-deps.sh`):

    cd openmls/proofs/openmls-full/lean
    lake build Harness
    ../Harness/run.sh                         # all vectors, from ../../../test_vectors
    ../Harness/run.sh <dir> tree-math,welcome # a directory and a subset

`run.sh` exits with 0 iff every selected vector passes. It builds the crypto
provider (`ffi/build.sh`, needs `cargo` and a C compiler) on first use.
`CRYPTO_TEST=1 ../Harness/run.sh` runs `CryptoTest.lean` instead, known-answer
tests of the crypto provider itself. `lake env lean --run Harness/ModelsTest.lean`
tests the executable std models of `../Assumptions/` against the results std
gives on small inputs (no crypto provider needed).

## How it works

- `Run.lean` turns the result of an extracted function (`RustM`) into
  `Except`: a Rust panic is a failure with its error, never a silent pass.
- Crypto: `Crypto.lean` is an `OpenMlsCrypto` / `OpenMlsRand` / `Signer`
  instance that calls `openmls_rust_crypto` through a C ABI (`ffi/`: a small
  Rust crate and a C shim, loaded with `lean --load-dynlib`). The crypto
  provider is outside the extraction in Rust too (a trait parameter of
  openmls); randomness is a deterministic ChaCha20 stream.
- Dependencies without a Lean model: the functions of the dependencies that
  no library defines (`Assumptions/Deps.lean`) and the openmls functions
  without a body (`Assumptions/FunsExternal.lean`) are `opaque` constants
  whose runtime value is a stub. A stub that is reached prints
  `[stub] <name> called` on stderr and fails, so a check cannot pass through
  missing code.
- Std models: `Assumptions/MissingStdModels.lean` and `DepsModels.lean` give
  executable models of the std items the vectors reach (`HashMap`, `HashSet`,
  `BTreeMap` / `BTreeSet`, `Peekable`, iterator adapters, `SystemTime` /
  `Duration`, `AtomicBool`, ...), tested by `ModelsTest.lean`.
- `PskStorage.lean`: a minimal in-memory `StorageProvider` with the two
  methods the PSK vector uses (`write_psk`, `psk`); the others are stubs.

## Fidelity

The drivers call extracted code, except for the following, which are written
by hand in the drivers:

- Test-only Rust helpers that are not part of openmls proper:
  `From<KeyPackageIn> for KeyPackage` (welcome), `ParsedSignWithLabel`,
  `SignatureKeyPair` (crypto-basics); rebuilt from extracted functions and
  instances (`Signable`, `SignedStruct`, `Verifiable`).
- `VerifiableGroupInfo::verify` and `GroupContext::clone` (welcome): two of
  the 15 functions that the extraction leaves without a body (see the
  coverage section of `../README.md`). The driver calls the extracted
  `verify_no_out` (payload serialization, label, signature verification) and
  builds the `GroupInfo` value itself, as `verify` does; the clone of an
  immutable value is the value.
- Logging and formatting: `log` is modelled as disabled and `format!` returns
  the empty string, except for the `"MLS 1.0 " + label` of
  `Secret::kdf_expand_label`, the one `format!` whose result is used
  (`scripts/fix_format.py`).

## Not covered yet

| Vectors | What they need |
|---|---|
| `tree-validation`, `tree-operations`, `treekem` | drivers; executable versions of the cycle-broken `clone` / `eq` / `verify` of `LeafNode`, `KeyPackage`, ... |
| `kat_encryption_openmls`, `message-protection`, `passive-client-*` | a full in-memory `StorageProvider` (about 50 generic methods) and group-level drivers |
| `key-schedule-pq` | the post-quantum ciphersuites feature (not in the extracted default features) and a PQ crypto provider |
| `targeted-messages` | the `targeted-messages-draft` feature (not extracted) |
| `storage-stability` | serde and `serde_json` (serde impls are opaque in the extraction) |

The interpreter runs the extracted code at roughly 50 µs per input byte for
decoding: the megabyte-sized vectors (passive client) would take minutes
each. Compiling the extraction natively instead of interpreting it is the
next step for those.
