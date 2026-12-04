// Appended to the tagged private-root state tests by check_release.py --settlement.
#[test]
fn formal_release_private_updates_change_admission() {
    let mut fixture = PrivateRoot::new();
    let first = fixture.prove(&Script::write(vec![1]), vec![]);
    let second = fixture.prove(&Script::write(vec![2]), vec![]);
    let predecessor = Commitment::new(&fixture.account_id, &fixture.pre_account);
    let spend = Nullifier::for_account_update(&predecessor, &fixture.keys.nsk());
    let outputs = |tx: &PrivacyPreservingTransaction| {
        let [note] = tx.message.execution.commitments().try_into().unwrap();
        let [(nullifier, root)] = tx.message.execution.nullifiers().try_into().unwrap();
        assert_eq!(nullifier, spend);
        (note, root)
    };
    let (first_note, first_root) = outputs(&first);
    let (second_note, second_root) = outputs(&second);
    assert_ne!(first_note, second_note);
    assert_eq!(first_root, second_root);
    assert!(!fixture.state.is_spent(&spend));

    let validate = |tx, state: &V03State| {
        crate::ValidatedStateDiff::from_privacy_preserving_transaction(tx, state, 1, 0).unwrap()
    };
    let first_diff = validate(&first, &fixture.state);
    assert!(first_diff.public_diff().is_empty());
    assert!(validate(&second, &fixture.state).public_diff().is_empty());
    let public_before = fixture.state.public_state.clone();
    fixture.state.apply_state_diff(first_diff).unwrap();
    assert!(fixture.state.public_state == public_before);
    assert!(fixture.state.get_proof_for_commitment(&first_note).is_some());
    assert!(fixture.state.get_proof_for_commitment(&second_note).is_none());
    assert!(fixture.state.is_known_commitment_root(&second_root));
    assert!(fixture.state.is_spent(&spend));

    let before_retry = fixture.state.genesis_fingerprint();
    let retry = fixture.state.transition_from_privacy_preserving_transaction(&second, 1, 0);
    assert!(matches!(retry, Err(LeeError::InvalidInput(ref reason)) if reason == "Nullifier already seen"));
    assert_eq!(fixture.state.genesis_fingerprint(), before_retry);
}

#[test]
fn formal_release_funded_history() {
    let recipient = test_public_account_keys_1().account_id();
    let payers = [
        (test_private_account_keys_1(), 4_u128, 3_u128),
        (test_private_account_keys_2(), 6, 4),
    ];
    let mut state = V03State::new().with_public_account_balances([(recipient, 10)]);
    for (keys, funds, _) in &payers {
        state = state.with_private_account(keys, &Account::funded(*funds));
    }
    let prepared = payers.each_ref().map(|(keys, funds, amount)| {
        let before = Account::funded(*funds);
        let id = AccountId::for_regular_private_account(&keys.npk(), &keys.vpk());
        let after = Account {
            nonce: before.nonce.private_account_nonce_increment(&keys.nsk()),
            ..Account::funded(funds - amount)
        };
        let tag = Nullifier::for_account_update(&Commitment::new(&id, &before), &keys.nsk());
        let successor = Commitment::new(&id, &after);
        let successor_tag = Nullifier::for_account_update(&successor, &keys.nsk());
        let tx = deshielded_balance_transfer_for_tests(keys, &before, &recipient, *amount, &state);
        (tx, tag, successor, successor_tag)
    });
    assert_ne!(prepared[0].1, prepared[1].1);
    for (_, tag, successor, _) in &prepared {
        assert!(!state.is_spent(tag));
        assert!(state.get_proof_for_commitment(successor).is_none());
    }
    for ((tx, _, _, _), balance) in prepared.iter().zip([13_u128, 17]) {
        state.transition_from_privacy_preserving_transaction(tx, 1, 0).unwrap();
        assert_eq!(state.get_account_by_id(recipient).data.native_balance(), Ok(balance));
    }
    for (_, tag, successor, successor_tag) in &prepared {
        assert!(state.is_spent(tag));
        assert!(state.get_proof_for_commitment(successor).is_some());
        assert!(!state.is_spent(successor_tag));
    }
    let before_retry = state.genesis_fingerprint();
    let retry = state.transition_from_privacy_preserving_transaction(&prepared[0].0, 1, 0);
    assert!(matches!(retry, Err(LeeError::InvalidInput(ref reason))
        if reason == &format!("Commitment {:?} already seen", prepared[0].2)));
    assert_eq!(state.genesis_fingerprint(), before_retry);
}

#[test]
fn formal_release_boundary_fee_table() {
    for error in [
        ExecutionError::CrossMessageMismatch { index: 1 },
        ExecutionError::BoundaryMismatch { index: 1 },
        ExecutionError::IncompleteBoundary,
    ] {
        assert!(LeeError::from(error).is_chargeable());
    }
    assert!(!LeeError::InvalidInput("malformed".into()).is_chargeable());
    assert!(!LeeError::UnknownProgram { at_root: true }.is_chargeable());
}

#[test]
fn formal_release_applied_projection() {
    use lee_core::{
        EphemeralSecretKey, PrivateAccountKind, PublicationMode, Recipient,
        program::{MessageBody, Publication, Response},
    };

    let mut fixture = PrivateRoot::new();
    let private = Actor::new(fixture.account_id, scripted_id());
    let public = Actor::new(test_public_account_keys_1().account_id(), TWIN);
    assert_ne!(private.program_account_id, public.program_account_id);
    let recipient = Recipient {
        npk: fixture.keys.npk(),
        vpk: fixture.keys.vpk(),
        kind: PrivateAccountKind::Regular,
        opening: None,
    };
    assert_eq!(recipient.address(), private.account_id);
    let binding = RecipientEncryption {
        recipient,
        esk: EphemeralSecretKey([9; 32]),
    }
    .bind_recovery();
    fixture.state = fixture
        .state
        .with_empty_public_accounts([public.account_id])
        .with_recovery_bindings([binding]);

    let event = |i| ProgramEvent {
        selector: [i; 8],
        data: vec![i],
    };
    let emitter = |i| Script {
        response: Response::keep_state().event(event(i)),
        ..Script::default()
    };
    let live = emitter(2)
        .send_async(private, &Script::write(vec![20]))
        .send_async(private, &Script::write(vec![21]));
    let root = emitter(1)
        .send_async(private, &Script::write(vec![10]))
        .send_sync(public, &live)
        .send_async(private, &Script::write(vec![11]));

    let proof = execute_and_prove(
        fixture.proving_input(&root, vec![public]),
        &Simulation::default(),
        &scripted_programs(),
        |_| SenderPresentation::Canonical,
        |_, _| false,
        |bodies| Ok(bodies.iter().map(|_| PublicationMode::Clear).collect()),
    )
    .unwrap();
    let tx = private_tx(proof, vec![], &[]);
    let publication = |from, marker| {
        Publication::Clear(MessageBody {
            from,
            to: private,
            message: borsh::to_vec(&Script::write(vec![marker])).unwrap(),
        })
    };
    assert_eq!(
        tx.message.execution.async_messages,
        vec![publication(private, 10), publication(private, 11)]
    );
    let [successor] = tx.message.execution.private_actions.as_slice() else {
        panic!("expected the single updated private root");
    };
    let diff =
        crate::ValidatedStateDiff::from_privacy_preserving_transaction(&tx, &fixture.state, 1, 0)
            .expect("the bound recipient accepts all four clear publications");
    let events = fixture.state.apply_state_diff(diff).unwrap();
    assert_eq!(events.len(), 1);
    assert_eq!(events[0].account_id, public.program_account_id);
    assert_eq!(events[0].event, event(2));
    let (note, _) = fixture
        .state
        .get_proof_for_commitment(&successor.commitment)
        .unwrap();
    assert_eq!(
        fixture.state.publications_from(0).collect::<Vec<_>>(),
        vec![
            (note + 1, publication(public, 20)),
            (note + 2, publication(public, 21)),
            (note + 3, publication(private, 10)),
            (note + 4, publication(private, 11)),
        ]
    );
}
