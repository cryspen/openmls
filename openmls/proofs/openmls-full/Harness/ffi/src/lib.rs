//! C ABI over `openmls_rust_crypto` for the Lean harness (see `../Crypto.lean`).
//!
//! One entry point, `ohf_call(inp, n, &mut outlen) -> *mut u8` (free with
//! `ohf_free`). Request: `op: u8` followed by arguments, each as
//! `len: u32 LE` + bytes. Enums and integers are sent as 4-byte LE values:
//! the constructor index of the Lean inductive (= declaration order of the
//! Rust enum), `usize` as u32. Response: `status: u8` (0 = ok, otherwise
//! 1 + index of the `CryptoError` constructor) then, if ok, the outputs, each
//! as `len: u32 LE` + bytes.
//!
//! Randomness: one process-global ChaCha20 stream, seeded by op 0
//! (`seed = SHA-256(arg)`) and by a fixed default otherwise: deterministic
//! runs, NOT secure.

use openmls_rust_crypto::RustCrypto;
use openmls_traits::{
    crypto::OpenMlsCrypto,
    types::{
        AeadType, Ciphersuite, CryptoError, HashType, HpkeAeadType, HpkeCiphertext, HpkeConfig,
        HpkeKdfType, HpkeKemType, SignatureScheme,
    },
};
use p256::{ecdsa::SigningKey, elliptic_curve::Generate as _};
use rand_core::{SeedableRng as _, TryRng as _};
use sha2::{Digest, Sha256};
use std::sync::Mutex;

type R = Result<Vec<Vec<u8>>, CryptoError>;

static RNG: Mutex<Option<rand_chacha::ChaCha20Rng>> = Mutex::new(None);

fn seeded(seed: &[u8]) -> rand_chacha::ChaCha20Rng {
    let s: [u8; 32] = Sha256::digest(seed).into();
    rand_chacha::ChaCha20Rng::from_seed(s)
}

fn with_rng<T>(f: impl FnOnce(&mut rand_chacha::ChaCha20Rng) -> T) -> Result<T, CryptoError> {
    let mut g = RNG.lock().map_err(|_| CryptoError::InsufficientRandomness)?;
    let rng = g.get_or_insert_with(|| seeded(b"openmls-harness default seed"));
    Ok(f(rng))
}

fn rand_bytes(n: usize) -> Result<Vec<u8>, CryptoError> {
    with_rng(|r| {
        let mut v = vec![0u8; n];
        r.try_fill_bytes(&mut v).map(|_| v)
    })?
    .map_err(|_| CryptoError::InsufficientRandomness)
}

struct Args<'a>(&'a [u8]);
impl<'a> Args<'a> {
    fn bytes(&mut self) -> Result<&'a [u8], CryptoError> {
        if self.0.len() < 4 {
            return Err(CryptoError::InvalidLength);
        }
        let n = u32::from_le_bytes(self.0[..4].try_into().unwrap()) as usize;
        if self.0.len() < 4 + n {
            return Err(CryptoError::InvalidLength);
        }
        let (b, rest) = self.0[4..].split_at(n);
        self.0 = rest;
        Ok(b)
    }
    fn int(&mut self) -> Result<u32, CryptoError> {
        let b = self.bytes()?;
        Ok(u32::from_le_bytes(b.try_into().map_err(|_| CryptoError::InvalidLength)?))
    }
    fn hash(&mut self) -> Result<HashType, CryptoError> {
        Ok(match self.int()? {
            0 => HashType::Sha2_256,
            1 => HashType::Sha2_384,
            2 => HashType::Sha2_512,
            _ => return Err(CryptoError::UnsupportedHashAlgorithm),
        })
    }
    fn aead(&mut self) -> Result<AeadType, CryptoError> {
        Ok(match self.int()? {
            0 => AeadType::Aes128Gcm,
            1 => AeadType::Aes256Gcm,
            2 => AeadType::ChaCha20Poly1305,
            _ => return Err(CryptoError::UnsupportedAeadAlgorithm),
        })
    }
    fn sig(&mut self) -> Result<SignatureScheme, CryptoError> {
        Ok(match self.int()? {
            0 => SignatureScheme::ECDSA_SECP256R1_SHA256,
            1 => SignatureScheme::ECDSA_SECP384R1_SHA384,
            2 => SignatureScheme::ECDSA_SECP521R1_SHA512,
            3 => SignatureScheme::ED25519,
            4 => SignatureScheme::ED448,
            _ => return Err(CryptoError::UnsupportedSignatureScheme),
        })
    }
    fn hpke(&mut self) -> Result<HpkeConfig, CryptoError> {
        let kem = match self.int()? {
            0 => HpkeKemType::DhKemP256,
            1 => HpkeKemType::DhKemP384,
            2 => HpkeKemType::DhKemP521,
            3 => HpkeKemType::DhKem25519,
            4 => HpkeKemType::DhKem448,
            _ => return Err(CryptoError::UnsupportedCiphersuite),
        };
        let kdf = match self.int()? {
            0 => HpkeKdfType::HkdfSha256,
            1 => HpkeKdfType::HkdfSha384,
            2 => HpkeKdfType::HkdfSha512,
            _ => return Err(CryptoError::UnsupportedKdf),
        };
        let aead = match self.int()? {
            0 => HpkeAeadType::AesGcm128,
            1 => HpkeAeadType::AesGcm256,
            2 => HpkeAeadType::ChaCha20Poly1305,
            3 => HpkeAeadType::Export,
            _ => return Err(CryptoError::UnsupportedAeadAlgorithm),
        };
        Ok(HpkeConfig(kem, kdf, aead))
    }
}

fn keygen(alg: SignatureScheme) -> R {
    // Same key formats as `RustCrypto::signature_key_gen`, but from our seeded stream.
    match alg {
        SignatureScheme::ED25519 => with_rng(|rng| {
            let sk = ed25519_dalek::SigningKey::generate(rng);
            vec![sk.to_bytes().to_vec(), sk.verifying_key().to_bytes().to_vec()]
        }),
        SignatureScheme::ECDSA_SECP256R1_SHA256 => with_rng(|rng| {
            let k = SigningKey::generate_from_rng(rng);
            vec![
                k.to_bytes().as_slice().to_vec(),
                k.verifying_key().to_sec1_point(false).as_bytes().to_vec(),
            ]
        }),
        SignatureScheme::ECDSA_SECP384R1_SHA384 => with_rng(|rng| {
            let k = p384::ecdsa::SigningKey::generate_from_rng(rng);
            vec![
                k.to_bytes().as_slice().to_vec(),
                k.verifying_key().to_sec1_point(false).as_bytes().to_vec(),
            ]
        }),
        _ => Err(CryptoError::UnsupportedSignatureScheme),
    }
}

fn dispatch(inp: &[u8]) -> R {
    let c = RustCrypto::default();
    let (&op, rest) = inp.split_first().ok_or(CryptoError::InvalidLength)?;
    let mut a = Args(rest);
    match op {
        0 => {
            let s = a.bytes()?;
            *RNG.lock().map_err(|_| CryptoError::InsufficientRandomness)? = Some(seeded(s));
            Ok(vec![])
        }
        1 => Ok(vec![c.hash(a.hash()?, a.bytes()?)?]),
        2 => Ok(vec![c.hmac(a.hash()?, a.bytes()?, a.bytes()?)?.as_slice().to_vec()]),
        3 => Ok(vec![c.hkdf_extract(a.hash()?, a.bytes()?, a.bytes()?)?.as_slice().to_vec()]),
        4 => {
            let (h, prk, info, n) = (a.hash()?, a.bytes()?, a.bytes()?, a.int()? as usize);
            Ok(vec![c.hkdf_expand(h, prk, info, n)?.as_slice().to_vec()])
        }
        5 => {
            let (t, k, d, n, ad) = (a.aead()?, a.bytes()?, a.bytes()?, a.bytes()?, a.bytes()?);
            Ok(vec![c.aead_encrypt(t, k, d, n, ad)?])
        }
        6 => {
            let (t, k, d, n, ad) = (a.aead()?, a.bytes()?, a.bytes()?, a.bytes()?, a.bytes()?);
            Ok(vec![c.aead_decrypt(t, k, d, n, ad)?])
        }
        7 => keygen(a.sig()?),
        8 => {
            let (s, d, k) = (a.sig()?, a.bytes()?, a.bytes()?);
            Ok(vec![c.sign(s, d, k)?])
        }
        9 => {
            let (s, d, pk, sg) = (a.sig()?, a.bytes()?, a.bytes()?, a.bytes()?);
            c.verify_signature(s, d, pk, sg)?;
            Ok(vec![])
        }
        10 => {
            let (cfg, pk, info, aad, pt) = (a.hpke()?, a.bytes()?, a.bytes()?, a.bytes()?, a.bytes()?);
            let ct = c.hpke_seal(cfg, pk, info, aad, pt)?;
            Ok(vec![ct.kem_output.as_slice().to_vec(), ct.ciphertext.as_slice().to_vec()])
        }
        11 => {
            let (cfg, kem, ct, sk, info, aad) =
                (a.hpke()?, a.bytes()?, a.bytes()?, a.bytes()?, a.bytes()?, a.bytes()?);
            let input = HpkeCiphertext { kem_output: kem.to_vec().into(), ciphertext: ct.to_vec().into() };
            Ok(vec![c.hpke_open(cfg, &input, sk, info, aad)?])
        }
        12 => {
            let (cfg, pk, info, ctx, n) = (a.hpke()?, a.bytes()?, a.bytes()?, a.bytes()?, a.int()? as usize);
            let (enc, sec) = c.hpke_setup_sender_and_export(cfg, pk, info, ctx, n)?;
            Ok(vec![enc, sec.to_vec()])
        }
        13 => {
            let (cfg, enc, sk, info, ctx, n) =
                (a.hpke()?, a.bytes()?, a.bytes()?, a.bytes()?, a.bytes()?, a.int()? as usize);
            Ok(vec![c.hpke_setup_receiver_and_export(cfg, enc, sk, info, ctx, n)?.to_vec()])
        }
        14 => {
            let kp = c.derive_hpke_keypair(a.hpke()?, a.bytes()?)?;
            Ok(vec![(&*kp.private).to_vec(), kp.public])
        }
        15 => Ok(vec![rand_bytes(a.int()? as usize)?]),
        16 => {
            let cs = Ciphersuite::try_from(a.int()? as u16).map_err(|_| CryptoError::UnsupportedCiphersuite)?;
            c.supports(cs)?;
            Ok(vec![])
        }
        17 => Ok(vec![c
            .supported_ciphersuites()
            .iter()
            .flat_map(|cs| (*cs as u16).to_le_bytes())
            .collect()]),
        _ => Err(CryptoError::InvalidLength),
    }
}

fn encode(r: R) -> Vec<u8> {
    match r {
        Ok(outs) => {
            let mut v = vec![0u8];
            for o in outs {
                v.extend((o.len() as u32).to_le_bytes());
                v.extend(o);
            }
            v
        }
        Err(e) => vec![1 + e as u8],
    }
}

/// # Safety
/// `inp` points to `n` readable bytes; `outlen` is writable.
#[no_mangle]
pub unsafe extern "C" fn ohf_call(inp: *const u8, n: usize, outlen: *mut usize) -> *mut u8 {
    let input = if n == 0 { &[][..] } else { std::slice::from_raw_parts(inp, n) };
    let r = std::panic::catch_unwind(|| dispatch(input)).unwrap_or(Err(CryptoError::CryptoLibraryError));
    let b = encode(r).into_boxed_slice();
    *outlen = b.len();
    Box::into_raw(b) as *mut u8
}

/// # Safety
/// `p`, `n` come from `ohf_call`.
#[no_mangle]
pub unsafe extern "C" fn ohf_free(p: *mut u8, n: usize) {
    drop(Box::from_raw(std::slice::from_raw_parts_mut(p, n)));
}
