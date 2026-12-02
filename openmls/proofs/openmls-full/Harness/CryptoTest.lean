/- Known-answer tests of the FFI crypto provider (`Crypto.lean`), through the
extracted trait structure `OpenMlsCrypto`, plus one extracted openmls function
running on the instance. From `lean/`:
  lake env lean --load-dynlib=.lake/ffi/libopenmls_harness_ffi.so --run Harness/CryptoTest.lean -/
import Harness.Crypto
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls openmls.openmls_traits.types openmls_traits.types

namespace Harness.CryptoTest
open Harness Harness.Crypto

def hexOf (b : ByteArray) : String :=
  b.foldl (fun s x => s ++ (if x < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 x.toNat)) ""

def ba (hex : String) : ByteArray :=
  match unhex hex with
  | .ok l => ⟨(l.map Nat.toUInt8).toArray⟩
  | .error e => panic! e

def sl (hex : String) : Slice Std.U8 := baToSlice (ba hex)
def sOf (s : String) : Slice Std.U8 := baToSlice s.toUTF8

def C := cryptoProvider

/-- Run an `Ok`/`Err` provider result and render it as hex (or the error). -/
def res {E} [Repr E] (x : RustM (core.result.Result ByteArray E)) : String :=
  match Harness.run x with
  | .ok (.Ok b) => hexOf b
  | .ok (.Err e) => s!"Err {repr e}"
  | .error e => s!"RustM {e}"

def okOrErr {α E} [Repr E] (x : RustM (core.result.Result α E)) (f : α → String) : String :=
  match Harness.run x with
  | .ok (.Ok b) => f b
  | .ok (.Err e) => s!"Err {repr e}"
  | .error e => s!"RustM {e}"

instance : Repr CryptoError := ⟨fun e _ => match e with
  | .CryptoLibraryError => "CryptoLibraryError" | .AeadDecryptionError => "AeadDecryptionError"
  | .HpkeDecryptionError => "HpkeDecryptionError" | .InvalidSignature => "InvalidSignature"
  | .UnsupportedCiphersuite => "UnsupportedCiphersuite" | _ => "other CryptoError"⟩

/-- Run a provider call, failing on `Err`. -/
def get {α} (what : String) (x : RustM (core.result.Result α CryptoError)) : IO α := do
  match ← runIO what x with
  | .Ok a => pure a
  | .Err e => throw (IO.userError s!"{what}: {repr e}")

def vh (v : alloc.vec.Vec Std.U8) : String := hexOf (sliceToBA v)
def sh (v : tls_codec.quic_vec.secret_bytes.SecretVLBytes) : String := vh v.vec

def main : IO UInt32 := do
  let chk : String → String → String → IO Bool := fun nm g w => do
    if g == w then
      IO.println s!"ok   {nm}"
      pure true
    else
      IO.println s!"FAIL {nm}\n  got  {g}\n  want {w}"
      pure false
  let mut results : Array Bool := #[]
  -- SHA-256("abc")
  results := results.push (← chk "sha256 abc"
    (okOrErr (C.hash default .Sha2_256 (sOf "abc")) vh)
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  -- SHA-384/512 of "abc"
  results := results.push (← chk "sha384 abc"
    (okOrErr (C.hash default .Sha2_384 (sOf "abc")) vh)
    "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7")
  results := results.push (← chk "sha512 abc"
    (okOrErr (C.hash default .Sha2_512 (sOf "abc")) vh)
    "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f")
  -- HMAC-SHA256, RFC 4231 test case 1
  results := results.push (← chk "hmac-sha256 rfc4231 #1"
    (okOrErr (C.hmac default .Sha2_256 (sl "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b") (sOf "Hi There")) sh)
    "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
  -- HKDF-SHA256, RFC 5869 test case 1
  let ikm := "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"
  let prk := "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
  results := results.push (← chk "hkdf-extract rfc5869 #1"
    (okOrErr (C.hkdf_extract default .Sha2_256 (sl "000102030405060708090a0b0c") (sl ikm)) sh) prk)
  results := results.push (← chk "hkdf-expand rfc5869 #1"
    (okOrErr (C.hkdf_expand default .Sha2_256 (sl prk) (sl "f0f1f2f3f4f5f6f7f8f9") ⟨42⟩) sh)
    "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865")
  -- AES-128-GCM (GCM spec test case 4: with AAD)
  let key := "feffe9928665731c6d6a8f9467308308"
  let nonce := "cafebabefacedbaddecaf888"
  let pt := "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"
  let aad := "feedfacedeadbeeffeedfacedeadbeefabaddad2"
  let aesCt := "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091" ++ "5bc94fbc3221a5db94fae95ae7121a47"
  results := results.push (← chk "aes128gcm encrypt (GCM tc4)"
    (okOrErr (C.aead_encrypt default .Aes128Gcm (sl key) (sl pt) (sl nonce) (sl aad)) vh) aesCt)
  results := results.push (← chk "aes128gcm decrypt"
    (okOrErr (C.aead_decrypt default .Aes128Gcm (sl key) (sl aesCt) (sl nonce) (sl aad)) vh) pt)
  results := results.push (← chk "aes128gcm decrypt, bad tag -> error"
    (okOrErr (C.aead_decrypt default .Aes128Gcm (sl key) (sl ((aesCt.take (aesCt.length - 1)).toString ++ "0")) (sl nonce) (sl aad)) vh)
    "Err AeadDecryptionError")
  -- ChaCha20-Poly1305, RFC 8439 2.8.2
  let ckey := "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
  let cnonce := "070000004041424344454647"
  let caad := "50515253c0c1c2c3c4c5c6c7"
  let cpt := (("4c616469657320616e642047656e746c656d656e206f662074686520636c617373206f66202739393a204966204920636f756c64206f6666657220796f75206f6e6c79206f6e652074697020666f7220746865206675747572652c2073756e73637265656e20776f756c642062652069742e"))
  let cct := "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116" ++ "1ae10b594f09e26a7e902ecbd0600691"
  results := results.push (← chk "chacha20poly1305 encrypt (RFC 8439)"
    (okOrErr (C.aead_encrypt default .ChaCha20Poly1305 (sl ckey) (sl cpt) (sl cnonce) (sl caad)) vh) cct)
  results := results.push (← chk "chacha20poly1305 decrypt"
    (okOrErr (C.aead_decrypt default .ChaCha20Poly1305 (sl ckey) (sl cct) (sl cnonce) (sl caad)) vh) cpt)
  -- Ed25519, RFC 8032 test 1 (empty message)
  let sk := "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
  let pk := "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
  let sig := "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
  results := results.push (← chk "ed25519 sign (RFC 8032 #1)"
    (okOrErr (C.sign default .ED25519 (sl "") (sl sk)) vh) sig)
  results := results.push (← chk "ed25519 verify"
    (okOrErr (C.verify_signature default .ED25519 (sl "") (sl pk) (sl sig)) (fun _ => "valid")) "valid")
  results := results.push (← chk "ed25519 verify, wrong message -> error"
    (okOrErr (C.verify_signature default .ED25519 (sl "00") (sl pk) (sl sig)) (fun _ => "valid")) "Err InvalidSignature")
  -- key generation is deterministic under a seed, and the keys work
  seedRng "seed A".toUTF8
  let (skG, pkG) ← get "keygen" (C.signature_key_gen default .ED25519)
  seedRng "seed A".toUTF8
  let (skG2, _) ← get "keygen" (C.signature_key_gen default .ED25519)
  results := results.push (← chk "signature_key_gen deterministic under seed" (toString (vh skG == vh skG2)) "true")
  let v2 ← get "sign" (C.sign default .ED25519 (sl "abcd") skG)
  results := results.push (← chk "keygen+sign+verify (ed25519)"
    (okOrErr (C.verify_signature default .ED25519 (sl "abcd") pkG v2) (fun _ => "valid")) "valid")
  -- P-256 ECDSA round trip
  let (skP, pkP) ← get "p256 keygen" (C.signature_key_gen default .ECDSA_SECP256R1_SHA256)
  let sgP ← get "p256 sign" (C.sign default .ECDSA_SECP256R1_SHA256 (sl "abcd") skP)
  results := results.push (← chk "ecdsa-p256 keygen/sign/verify"
    (okOrErr (C.verify_signature default .ECDSA_SECP256R1_SHA256 (sl "abcd") pkP sgP) (fun _ => "valid")) "valid")
  -- HPKE: derive keypair determinism, seal -> open round trip (X25519/SHA-256/AES-128-GCM)
  let cfg : HpkeConfig := (.DhKem25519, .HkdfSha256, .AesGcm128)
  let ikmH := sl "0000000000000000000000000000000000000000000000000000000000000001"
  let kA ← get "derive" (C.derive_hpke_keypair default cfg ikmH)
  let kB ← get "derive" (C.derive_hpke_keypair default cfg ikmH)
  results := results.push (← chk "derive_hpke_keypair deterministic"
    (toString (vh kA.public == vh kB.public && sh kA.private == sh kB.private && (vh kA.public).length == 64)) "true")
  let c ← get "seal" (C.hpke_seal default cfg kA.public (sl "01") (sl "02") (sl "68656c6c6f"))
  results := results.push (← chk "hpke seal -> open"
    (okOrErr (C.hpke_open default cfg c kA.private.vec (sl "01") (sl "02")) vh) "68656c6c6f")
  results := results.push (← chk "hpke open, wrong aad -> error"
    (okOrErr (C.hpke_open default cfg c kA.private.vec (sl "01") (sl "03")) vh) "Err HpkeDecryptionError")
  -- HPKE export (FFI level; the trait methods cannot return `ExporterSecret`)
  match hpkeSetupSenderAndExport cfg (sliceToBA kA.public) "01".toUTF8 "ctx".toUTF8 16 with
  | .ok [enc, sec] =>
    match hpkeSetupReceiverAndExport cfg enc (sliceToBA kA.private.vec) "01".toUTF8 "ctx".toUTF8 16 with
    | .ok [sec'] => results := results.push (← chk "hpke export sender = receiver" (hexOf sec) (hexOf sec'))
    | _ => results := results.push (← chk "hpke receiver export" "Err" "ok")
  | _ => results := results.push (← chk "hpke sender export" "Err" "ok")
  -- supports / supported ciphersuites
  let sup ← runIO "supported" (C.supported_ciphersuites default)
  results := results.push (← chk "supported_ciphersuites count" (toString sup.val.length) "3")
  results := results.push (← chk "supports(cs 4) -> error"
    (okOrErr (C.supports default .MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448) (fun _ => "ok")) "Err UnsupportedCiphersuite")
  -- Rand
  seedRng "seed B".toUTF8
  let r1 ← runIO "rand" (randProvider.random_vec default ⟨16⟩)
  seedRng "seed B".toUTF8
  let r2 ← runIO "rand" (randProvider.random_vec default ⟨16⟩)
  let rr := match r1, r2 with | .Ok a, .Ok b => (vh a == vh b && (vh a).length == 32) | _, _ => false
  results := results.push (← chk "random_vec deterministic under seed" (toString rr) "true")
  -- An extracted openmls function on the instance: Secret::hkdf_expand
  -- (RFC 5869 #1 prk as the secret; hash algorithm from the ciphersuite table).
  let secret : ciphersuite.secret.Secret := ⟨baToSecret (ba prk)⟩
  let r ← runIO "Secret.hkdf_expand"
    (ciphersuite.secret.Secret.hkdf_expand cryptoProvider secret default
      .MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 (sl "f0f1f2f3f4f5f6f7f8f9") ⟨42⟩)
  results := results.push (← chk "extracted Secret.hkdf_expand"
    (match r with | .Ok s => sh s.value | .Err _ => "Err")
    "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865")
  let bad := results.filter (!·) |>.size
  IO.println s!"{results.size - bad} / {results.size} crypto checks pass"
  pure (if bad == 0 then 0 else 1)

end Harness.CryptoTest

def main : IO UInt32 := Harness.CryptoTest.main
