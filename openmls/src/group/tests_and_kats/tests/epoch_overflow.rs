//! A joiner accepts any epoch from the GroupInfo of a Welcome; the epoch
//! increment of its next commit then overflows (`GroupEpoch::increment`).

use crate::group::tests_and_kats::utils::generate_credential_with_key;
use crate::{
    framing::MlsMessageIn, group::*, key_packages::KeyPackage, treesync::LeafNodeParameters,
};

#[openmls_test::openmls_test]
fn welcome_with_max_epoch_overflows_on_next_commit<Provider: crate::storage::OpenMlsProvider>(
    ciphersuite: Ciphersuite,
    provider: &Provider,
) {
    let alice_provider = &Provider::default();
    let bob_provider = &Provider::default();

    let alice = generate_credential_with_key(
        b"Alice".to_vec(),
        ciphersuite.signature_algorithm(),
        alice_provider,
    );
    let bob = generate_credential_with_key(
        b"Bob".to_vec(),
        ciphersuite.signature_algorithm(),
        bob_provider,
    );
    let bob_key_package = KeyPackage::builder()
        .build(
            ciphersuite,
            bob_provider,
            &bob.signer,
            bob.credential_with_key.clone(),
        )
        .unwrap();

    let config = MlsGroupCreateConfig::builder()
        .ciphersuite(ciphersuite)
        .use_ratchet_tree_extension(true)
        .build();
    let mut alice_group = MlsGroup::new(
        alice_provider,
        &alice.signer,
        &config,
        alice.credential_with_key.clone(),
    )
    .unwrap();

    // A malicious (or buggy) inviter: its group context claims epoch
    // u64::MAX - 1, so the Welcome for the next epoch carries u64::MAX.
    alice_group
        .context_mut()
        .set_epoch(GroupEpoch::from(u64::MAX - 1));

    let (_commit, welcome, _group_info) = alice_group
        .add_members(
            alice_provider,
            &alice.signer,
            core::slice::from_ref(bob_key_package.key_package()),
        )
        .unwrap();
    alice_group.merge_pending_commit(alice_provider).unwrap();
    assert_eq!(alice_group.epoch().as_u64(), u64::MAX);

    // Bob joins through the public API: nothing rejects the epoch.
    let welcome = MlsMessageIn::from(welcome).into_welcome().unwrap();
    let mut bob_group =
        StagedWelcome::new_from_welcome(bob_provider, config.join_config(), welcome, None)
            .expect("Welcome rejected")
            .into_group(bob_provider)
            .expect("join failed");
    assert_eq!(bob_group.epoch().as_u64(), u64::MAX);

    // Bob's first commit increments the epoch past u64::MAX.
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        bob_group.self_update(bob_provider, &bob.signer, LeafNodeParameters::default())
    }));

    if cfg!(debug_assertions) {
        // Debug build: arithmetic overflow panic.
        let err = result.expect_err("expected an overflow panic");
        let msg = err
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| err.downcast_ref::<&str>().copied())
            .unwrap_or("");
        assert!(msg.contains("overflow"), "unexpected panic: {msg}");
    } else {
        // Release build: the epoch silently wraps to 0.
        result
            .expect("no panic in release")
            .expect("self_update failed");
        bob_group.merge_pending_commit(bob_provider).unwrap();
        assert_eq!(bob_group.epoch().as_u64(), 0);
    }
}
