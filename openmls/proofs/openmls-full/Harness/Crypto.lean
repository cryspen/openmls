/- Crypto provider for the harness: FFI to `openmls_rust_crypto` (trusted base).

The Rust side is `ffi/` (one entry point, `ohf_call`); the C glue `ffi/shim.c`
exports the symbols the Lean interpreter looks up for `ffiCall`. Run with
`--load-dynlib=.lake/ffi/libopenmls_harness_ffi.so` (see `run.sh`).

Protocol (details in `ffi/src/lib.rs`): request = `op` byte, then arguments as
`len:u32 LE ++ bytes` (enums and `usize` as 4-byte LE: constructor index / value);
response = status byte (0 ok, else 1 + `CryptoError` constructor index), then the
outputs as `len:u32 LE ++ bytes`.

Instances: `cryptoProvider : OpenMlsCrypto HarnessCrypto`, `randProvider :
OpenMlsRand HarnessCrypto Unit`, `signerInst : Signer HarnessSigner`.
Not provided: `hpke_setup_{sender,receiver}_and_export` return `Err
CryptoLibraryError`: `ExporterSecret` is an `axiom` type in `Deps.lean`, so no
value can be built (the FFI ops 12/13 work: see `hpkeSetupSenderAndExport`).
Randomness is a process-global deterministic ChaCha20 stream (`seedRng`): the
`RustM` methods are pure functions to Lean, so the compiler may merge two
identical calls in one function: fine for the vectors, not for real use. -/
import Harness.Bytes
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

namespace Harness.Crypto
open openmls openmls.openmls_traits.types openmls_traits.types

/-- The raw FFI call (`ffi/shim.c`; the interpreter looks up `lp_OpenmlsFull_Harness_Crypto_ffiCall`). -/
@[extern "ohf_call_lean"]
opaque ffiCall (req : @& ByteArray) : ByteArray

/-! ### Conversions -/

def sliceToBA (s : Slice Std.U8) : ByteArray :=
  s.val.foldl (fun b x => b.push x.bv.toNat.toUInt8) ByteArray.empty

def mkSlice {α : Type} (l : List α) : Slice α :=
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (Nat.zero_le _)

def baToSlice (b : ByteArray) : Slice Std.U8 :=
  mkSlice (b.data.toList.map (fun x => (⟨BitVec.ofNat 8 x.toNat⟩ : Std.U8)))

def baToVec (b : ByteArray) : alloc.vec.Vec Std.U8 := baToSlice b

def baToSecret (b : ByteArray) : tls_codec.quic_vec.secret_bytes.SecretVLBytes :=
  ⟨baToVec b⟩

def le32 (n : Nat) : ByteArray :=
  ⟨#[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]⟩

def rdLe32 (b : ByteArray) (i : Nat) : Nat :=
  (b.get! i).toNat + (b.get! (i+1)).toNat * 256 + (b.get! (i+2)).toNat * 65536
    + (b.get! (i+3)).toNat * 16777216

/-- Request: op, then length-prefixed arguments. -/
def req (op : Nat) (args : List ByteArray) : ByteArray :=
  args.foldl (fun r a => r ++ le32 a.size ++ a) (ByteArray.mk #[op.toUInt8])

def int (n : Nat) : ByteArray := le32 n

/-- Split the response into its outputs. -/
def outputs (r : ByteArray) : List ByteArray :=
  let rec go (fuel i : Nat) : List ByteArray :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if i + 4 ≤ r.size then
        let n := rdLe32 r i
        r.extract (i + 4) (i + 4 + n) :: go fuel (i + 4 + n)
      else []
  go r.size 1

def errOfIdx : Nat → CryptoError
  | 0 => .CryptoLibraryError | 1 => .AeadDecryptionError | 2 => .HpkeDecryptionError
  | 3 => .HpkeEncryptionError | 4 => .UnsupportedSignatureScheme | 5 => .KdfLabelTooLarge
  | 6 => .KdfSerializationError | 7 => .HkdfOutputLengthInvalid | 8 => .InsufficientRandomness
  | 9 => .InvalidSignature | 10 => .UnsupportedAeadAlgorithm | 11 => .UnsupportedKdf
  | 12 => .InvalidLength | 13 => .UnsupportedHashAlgorithm | 14 => .SignatureEncodingError
  | 15 => .SignatureDecodingError | 16 => .SenderSetupError | 17 => .ReceiverSetupError
  | 18 => .ExporterError | 19 => .UnsupportedCiphersuite | 20 => .TlsSerializationError
  | 21 => .TooMuchData | 22 => .SigningError | _ => .InvalidPublicKey

/-- Run an operation: the outputs, or the Rust `CryptoError`. -/
def call (op : Nat) (args : List ByteArray) : Except CryptoError (List ByteArray) :=
  let r := ffiCall (req op args)
  if r.size == 0 then .error .CryptoLibraryError
  else if r.get! 0 == 0 then .ok (outputs r)
  else .error (errOfIdx ((r.get! 0).toNat - 1))

/-! ### Enum encodings (constructor index) -/

def hashIdx : HashType → Nat | .Sha2_256 => 0 | .Sha2_384 => 1 | .Sha2_512 => 2
def aeadIdx : AeadType → Nat | .Aes128Gcm => 0 | .Aes256Gcm => 1 | .ChaCha20Poly1305 => 2
def sigIdx : SignatureScheme → Nat
  | .ECDSA_SECP256R1_SHA256 => 0 | .ECDSA_SECP384R1_SHA384 => 1
  | .ECDSA_SECP521R1_SHA512 => 2 | .ED25519 => 3 | .ED448 => 4
def csIdx : Ciphersuite → Nat
  | .MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 => 1
  | .MLS_128_DHKEMP256_AES128GCM_SHA256_P256 => 2
  | .MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 => 3
  | .MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 => 4
  | .MLS_256_DHKEMP521_AES256GCM_SHA512_P521 => 5
  | .MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 => 6
  | .MLS_256_DHKEMP384_AES256GCM_SHA384_P384 => 7
def csOfValue : Nat → Option Ciphersuite
  | 1 => some .MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519
  | 2 => some .MLS_128_DHKEMP256_AES128GCM_SHA256_P256
  | 3 => some .MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519
  | 4 => some .MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448
  | 5 => some .MLS_256_DHKEMP521_AES256GCM_SHA512_P521
  | 6 => some .MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448
  | 7 => some .MLS_256_DHKEMP384_AES256GCM_SHA384_P384
  | _ => none
def hpkeArgs : HpkeConfig → List ByteArray
  | (kem, kdf, aead) =>
    [int (match kem with | .DhKemP256 => 0 | .DhKemP384 => 1 | .DhKemP521 => 2
                         | .DhKem25519 => 3 | .DhKem448 => 4),
     int (match kdf with | .HkdfSha256 => 0 | .HkdfSha384 => 1 | .HkdfSha512 => 2),
     int (match aead with | .AesGcm128 => 0 | .AesGcm256 => 1 | .ChaCha20Poly1305 => 2
                          | .Export => 3)]

/-! ### Operations on `ByteArray` (also usable without the extracted types) -/

/-- Seed the global RNG (`SHA-256(seed)` seeds ChaCha20). -/
def seedRng (seed : ByteArray) : IO Unit := do
  match call 0 [seed] with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "seedRng failed")

def hash (h : HashType) (d : ByteArray) := call 1 [int (hashIdx h), d]
def hmac (h : HashType) (k m : ByteArray) := call 2 [int (hashIdx h), k, m]
def hkdfExtract (h : HashType) (salt ikm : ByteArray) := call 3 [int (hashIdx h), salt, ikm]
def hkdfExpand (h : HashType) (prk info : ByteArray) (n : Nat) :=
  call 4 [int (hashIdx h), prk, info, int n]
def hpkeSetupSenderAndExport (c : HpkeConfig) (pk info ctx : ByteArray) (n : Nat) :=
  call 12 ([] ++ hpkeArgs c ++ [pk, info, ctx, int n])
def hpkeSetupReceiverAndExport (c : HpkeConfig) (enc sk info ctx : ByteArray) (n : Nat) :=
  call 13 (hpkeArgs c ++ [enc, sk, info, ctx, int n])

/-! ### Instances -/

/-- `Self` of the crypto and rand instances (stateless: the RNG is global). -/
structure HarnessCrypto where
  deriving Inhabited

private def single (r : Except CryptoError (List ByteArray)) :
    core.result.Result ByteArray CryptoError :=
  match r with
  | .ok [x] => .Ok x
  | .ok _ => .Err .CryptoLibraryError
  | .error e => .Err e

private def single' {α} (f : ByteArray → α) (r : Except CryptoError (List ByteArray)) :
    core.result.Result α CryptoError :=
  match single r with
  | .Ok x => .Ok (f x)
  | .Err e => .Err e

private def unit (r : Except CryptoError (List ByteArray)) : core.result.Result Unit CryptoError :=
  match r with | .ok _ => .Ok () | .error e => .Err e

private def pair (r : Except CryptoError (List ByteArray)) :
    core.result.Result (ByteArray × ByteArray) CryptoError :=
  match r with
  | .ok [a, b] => .Ok (a, b)
  | .ok _ => .Err .CryptoLibraryError
  | .error e => .Err e

private def sb := sliceToBA

def cryptoProvider : openmls_traits.crypto.OpenMlsCrypto HarnessCrypto where
  supports := fun _ cs => pure (unit (call 16 [int (csIdx cs)]))
  supported_ciphersuites := fun _ =>
    pure <| match call 17 [] with
      | .ok [b] => baToVecCS b
      | _ => mkSlice []
  hkdf_extract := fun _ h salt ikm => pure (single' baToSecret (hkdfExtract h (sb salt) (sb ikm)))
  hmac := fun _ h k m => pure (single' baToSecret (hmac h (sb k) (sb m)))
  hkdf_expand := fun _ h prk info n =>
    pure (single' baToSecret (hkdfExpand h (sb prk) (sb info) n.val))
  hash := fun _ h d => pure (single' baToVec (hash h (sb d)))
  aead_encrypt := fun _ a k d n ad =>
    pure (single' baToVec (call 5 [int (aeadIdx a), sb k, sb d, sb n, sb ad]))
  aead_decrypt := fun _ a k ct n ad =>
    pure (single' baToVec (call 6 [int (aeadIdx a), sb k, sb ct, sb n, sb ad]))
  signature_key_gen := fun _ s =>
    pure (match pair (call 7 [int (sigIdx s)]) with
      | .Ok (sk, pk) => .Ok (baToVec sk, baToVec pk) | .Err e => .Err e)
  verify_signature := fun _ s d pk sg =>
    pure (unit (call 9 [int (sigIdx s), sb d, sb pk, sb sg]))
  sign := fun _ s d k => pure (single' baToVec (call 8 [int (sigIdx s), sb d, sb k]))
  hpke_seal := fun _ c pk info aad pt =>
    pure (match pair (call 10 (hpkeArgs c ++ [sb pk, sb info, sb aad, sb pt])) with
      | .Ok (kem, ct) => .Ok ⟨⟨baToVec kem⟩, ⟨baToVec ct⟩⟩ | .Err e => .Err e)
  hpke_open := fun _ c ct sk info aad =>
    pure (single' baToVec
      (call 11 (hpkeArgs c ++ [sb ct.kem_output.vec, sb ct.ciphertext.vec, sb sk,
        sb info, sb aad])))
  hpke_setup_sender_and_export := fun _ _ _ _ _ _ => pure (.Err .CryptoLibraryError)
  hpke_setup_receiver_and_export := fun _ _ _ _ _ _ _ => pure (.Err .CryptoLibraryError)
  derive_hpke_keypair := fun _ c ikm =>
    pure (match pair (call 14 (hpkeArgs c ++ [sb ikm])) with
      | .Ok (sk, pk) => .Ok ⟨baToSecret sk, baToVec pk⟩ | .Err e => .Err e)
where
  baToVecCS (b : ByteArray) : alloc.vec.Vec Ciphersuite :=
    let l := (List.range (b.size / 2)).filterMap fun i =>
      csOfValue ((b.get! (2*i)).toNat + 256 * (b.get! (2*i+1)).toNat)
    mkSlice l

/-- Error type of the rand instance: the FFI RNG does not fail. -/
abbrev RandError := Unit

def debugUnit : core.fmt.Debug Unit := ⟨fun _ f => pure (.Ok (), f)⟩
def displayUnit : core.fmt.Display Unit := ⟨fun _ f => pure (.Ok (), f)⟩

def randProvider : openmls_traits.random.OpenMlsRand HarnessCrypto RandError where
  coreerrorErrorInst := { fmtDebugInst := debugUnit, fmtDisplayInst := displayUnit }
  corefmtDebugInst := debugUnit
  random_array := fun N _ =>
    pure (match call 15 [int N.val] with
      | .ok [b] =>
        let l := (baToSlice b).val
        if h : l.length = N.val then .Ok (Aeneas.Std.Array.from l h) else .Err ()
      | _ => .Err ())
  random_vec := fun _ n =>
    pure (match call 15 [int n.val] with | .ok [b] => .Ok (baToVec b) | _ => .Err ())

/-- A signature key as a `Signer` (the extracted `SignatureKeyPair` is built by the drivers). -/
structure HarnessSigner where
  scheme : SignatureScheme
  sk : ByteArray

def signerInst : openmls_traits.signatures.Signer HarnessSigner where
  sign := fun k payload =>
    pure (match call 8 [int (sigIdx k.scheme), sb payload, k.sk] with
      | .ok [b] => .Ok (baToVec b)
      | .ok _ => .Err .SigningError
      | .error e => .Err (.CryptoError e))
  signature_scheme := fun k => pure k.scheme

end Harness.Crypto
