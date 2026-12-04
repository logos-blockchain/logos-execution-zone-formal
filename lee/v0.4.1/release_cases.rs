// The private root and its public callee both emit an event and defer a message.
#[test]
fn formal_release_projection() {
    let keys = Keys::new(1);
    let owner = holder(&keys);
    let witnesses = [keys.regular(false)];
    let context = public_context(vec![ENTRY]);
    let event = |i| ProgramEvent {
        selector: [i; 8],
        data: vec![i],
    };
    let scripts = || {
        Script::default()
            .on(owner, move |input| {
                echo(
                    input,
                    Response::keep_state()
                        .event(event(1))
                        .send(send_to(ENTRY))
                        .send(async_message(owner, b"private")),
                )
            })
            .on(ENTRY, move |input| {
                echo(
                    input,
                    Response::keep_state()
                        .event(event(2))
                        .send(async_message(owner, b"public")),
                )
            })
    };
    let whole = whole(context.clone(), &witnesses, root(owner), &mut scripts()).unwrap();
    let private = private_part(
        context.clone(),
        &witnesses,
        root(owner),
        whole.predicted_cross_messages,
        &mut scripts(),
    )
    .unwrap();
    let public = PublicPart::new(context, None, private.boundary)
        .unwrap()
        .execute(&mut scripts())
        .unwrap();
    assert_eq!(whole.public.accounts, public.accounts);
    assert_eq!(
        whole.public.events,
        vec![(owner, event(1)), (ENTRY, event(2))]
    );
    assert_eq!(public.events, vec![(ENTRY, event(2))]);
    let private_body = stored(owner, owner, b"private");
    let public_body = stored(ENTRY, owner, b"public");
    assert_eq!(
        whole.public.async_messages,
        vec![private_body.clone(), public_body.clone()]
    );
    assert_eq!(private.async_messages, vec![private_body]);
    assert_eq!(public.async_messages, vec![public_body]);
}

#[test]
fn formal_release_prepared_threshold_across_heads() {
    let keys = Keys::new(11);
    let private = holder(&keys);
    let witnesses = [keys.regular(false)];
    let context = public_context(vec![ENTRY]);
    let script = |balance: u8| {
        Script::default()
            .on(private, |input| {
                let mut response = Response::keep_state();
                if input.message.is_empty() {
                    response = response.send(send_to(ENTRY));
                }
                echo(input, response)
            })
            .on(ENTRY, move |input| {
                let pre = input.pre_state[0];
                let callback = if pre < 10 { b"low".as_slice() } else { b"high".as_slice() };
                echo(input, Response::set_state(vec![pre + 1]).send(sync_message(private, callback)))
            })
            .actor_state(ENTRY, &[balance])
    };
    let preview = whole(context.clone(), &witnesses, root(private), &mut script(2)).unwrap();
    let prepared = private_part(
        context.clone(), &witnesses, root(private), preview.predicted_cross_messages, &mut script(2),
    ).unwrap();
    let live = PublicPart::new(context.clone(), None, prepared.boundary.clone()).unwrap()
        .execute(&mut script(4)).unwrap();
    assert_eq!(live.accounts[&ENTRY.account_id].actor_state(ENTRY.program_account_id), &data(&[5]));
    let stale = PublicPart::new(context.clone(), None, prepared.boundary).unwrap().execute(&mut script(10));
    assert!(matches!(stale, Err(ExecutionError::CrossMessageMismatch { index: 1 })));
    let fresh = whole(context, &witnesses, root(private), &mut script(10)).unwrap();
    assert_eq!(fresh.predicted_cross_messages, vec![vec![delivery(ENTRY, private, b"high")]]);
}

// Two live callbacks belong to the outer public segment. The first opens a
// quiet inner segment; the second arrives after that inner segment has closed.
#[test]
fn formal_release_innermost_open_group() {
    let root_keys = Keys::new(6);
    let callback_keys = Keys::new(7);
    let origin = holder(&root_keys);
    let callback = holder(&callback_keys);
    let context = public_context(vec![ENTRY, CALLEE]);
    let witnesses = [root_keys.regular(false), callback_keys.regular(false)];
    let private_handlers = |script: Script| {
        script
            .on(origin, sending(vec![send_to(ENTRY)]))
            .on(callback, |input| {
                let reply = if input.message == b"c1" {
                    Response::keep_state().send(send_to(CALLEE))
                } else {
                    Response::keep_state()
                };
                echo(input, reply)
            })
    };
    let public_handlers = |script: Script| {
        script
            .on(ENTRY, sending(vec![sync_message(callback, b"c1"), sync_message(callback, b"c2")]))
            .on(CALLEE, sending(Vec::new()))
    };
    let whole = whole(
        context.clone(), &witnesses, root(origin),
        &mut public_handlers(private_handlers(Script::default())),
    ).unwrap();
    let c1 = delivery(ENTRY, callback, b"c1");
    let c2 = delivery(ENTRY, callback, b"c2");
    assert_eq!(whole.predicted_cross_messages, vec![vec![c1.clone(), c2.clone()], vec![]]);

    let predict = |groups| private_part(
        context.clone(), &witnesses, root(origin), groups,
        &mut private_handlers(Script::default()),
    ).unwrap().boundary;
    let replay = |word| public_part(
        context.clone(), root_call(origin), word, &mut public_handlers(Script::default()),
    );
    let word = predict(whole.predicted_cross_messages);
    assert_eq!(word, vec![
        PrivateToPublic(delivery(origin, ENTRY, &[])), PublicToPrivate(c1.clone()),
        PrivateToPublic(delivery(callback, CALLEE, &[])), EndPublicSubtree, EndPrivateSubtree,
        PublicToPrivate(c2.clone()), EndPrivateSubtree, EndPublicSubtree,
    ]);
    replay(word).unwrap();

    // Moving c2 into the most recently created group still produces a private
    // word. The live public executor expects the quiet inner call to close at 3.
    let misplaced = predict(vec![vec![c1], vec![c2]]);
    assert!(matches!(replay(misplaced), Err(ExecutionError::BoundaryMismatch { index: 3 })));
}

// One actual message body at two positions, with two real Merkle roots for position zero.
#[test]
fn formal_release_spend_identity() {
    use crate::Commitment;
    use crate::{DummyOutput, MessageWitness, compute_digest_for_path};
    use sha2::{Digest as _, Sha256};
    let keys = Keys::new(1);
    let owner = holder(&keys);
    let witnesses = [keys.regular(false)];
    for rho in [None, Some([19; 32])] {
        let body = stored(ENTRY, owner, b"delivery");
        let cm = rho.as_ref().map_or_else(
            || Commitment::for_message(&body),
            |r| Commitment::for_sealed_message(&body, r),
        );
        let leaf: [u8; 32] = Sha256::digest(cm.to_byte_array()).into();
        let other = stored(ENTRY, owner, b"other");
        let other_cm = rho.as_ref().map_or_else(
            || Commitment::for_message(&other),
            |r| Commitment::for_sealed_message(&other, r),
        );
        let other_leaf: [u8; 32] = Sha256::digest(other_cm.to_byte_array()).into();
        let expected: [u8; 32] = Sha256::new()
            .chain_update(leaf)
            .chain_update(other_leaf)
            .finalize()
            .into();
        assert_ne!(leaf, other_leaf);
        assert_eq!(
            compute_digest_for_path(&cm, 0, &[other_leaf]).unwrap(),
            expected
        );
        assert_eq!(
            compute_digest_for_path(&other_cm, 1, &[leaf]).unwrap(),
            expected
        );
        let spend = |pos, path| {
            MessageWitness {
                body: body.clone(),
                rho,
                membership_proof: (pos, path),
                filler: DummyOutput::default(),
            }
            .spend(&witnesses)
        };
        let old = spend(0, vec![]).unwrap();
        let left = spend(0, vec![leaf]).unwrap();
        let right = spend(1, vec![leaf]).unwrap();
        assert_eq!(old.1, leaf);
        let doubled: [u8; 32] = Sha256::new()
            .chain_update(leaf)
            .chain_update(leaf)
            .finalize()
            .into();
        assert_eq!(left.1, doubled);
        assert_ne!(old.1, left.1);
        assert_eq!(old.0, left.0);
        assert_eq!(left.1, right.1);
        assert_ne!(left.0, right.0);
        assert!(spend(2, vec![leaf]).is_err());
    }
}

// Canonical and opened destinations resolve the recipient's key in either witness order.
#[test]
fn formal_release_receiver_key() {
    use crate::{Commitment, DummyOutput, MessageWitness, Nullifier};
    let keys = Keys::new(4);
    let mut unrelated = Keys::new(5).regular(false);
    unrelated.address_openings.insert(OPENING);
    let regular = keys.regular(false);
    let pda = keys.pda(id(9), PdaSeed::new([17; 32]));
    assert_ne!(regular.account_id(), pda.account_id());
    for mut receiver in [regular, pda] {
        let owner = receiver.account_id();
        let alias = owner.blinded(&OPENING);
        assert_ne!(owner, unrelated.account_id());
        assert_ne!(owner, alias);
        for address in [owner, alias] {
            let body = stored(ENTRY, Actor::new(address, id(8)), b"receive");
            let commitment = Commitment::for_message(&body);
            let claim = MessageWitness {
                body,
                rho: None,
                membership_proof: (0, vec![]),
                filler: DummyOutput::default(),
            };
            if address != owner {
                assert!(claim.spend(std::slice::from_ref(&receiver)).is_err());
                receiver.address_openings.insert(OPENING);
            }
            assert!(claim.spend(std::slice::from_ref(&unrelated)).is_err());
            let want = Nullifier::for_message(&keys.nsk(), &commitment, 0);
            let mut witnesses = [unrelated.clone(), receiver.clone()];
            assert_eq!(claim.spend(&witnesses).unwrap().0, want);
            witnesses.reverse();
            assert_eq!(claim.spend(&witnesses).unwrap().0, want);
        }
    }
}

// Updating the fixed empty predecessor uses exactly the initialization nullifier.
#[test]
fn formal_release_account_version() {
    use crate::{Commitment, compute_digest_for_path};
    let keys = Keys::new(3);
    let mut witness = keys.regular(false);
    let empty = crate::account::Account::default();
    let cm = Commitment::new(&witness.account_id(), &empty);
    let old_root = compute_digest_for_path(&cm, 0, &[]).unwrap();
    witness.nullifier = NullifierWitness::Init {
        commitment_root: old_root,
    };
    let (init, root, nonce) = witness.transition().unwrap();
    assert_eq!(root, old_root);
    let next = crate::account::Account {
        nonce,
        ..empty.clone()
    };
    let successor = Commitment::new(&witness.account_id(), &next);
    let sibling = compute_digest_for_path(&successor, 0, &[]).unwrap();
    witness.nullifier = NullifierWitness::Update {
        account: empty,
        membership_proof: (0, vec![sibling]),
    };
    let (update, new_root, next_nonce) = witness.transition().unwrap();
    assert_eq!(init, update);
    assert_eq!(nonce, next_nonce);
    assert_ne!(root, new_root);
    witness.nullifier = NullifierWitness::Update {
        account: next,
        membership_proof: (1, vec![old_root]),
    };
    let (next_version, other_root, _) = witness.transition().unwrap();
    assert_eq!(other_root, new_root);
    assert_ne!(next_version, update);
}

// Public core execution issues the body's bytes. On a two-leaf example the
// first publication is at physical position 1, following the recipient note.
// The circuit's MessageWitness spend and the private core consume that body.
#[test]
fn formal_release_deferred_native_credit_claim() {
    use crate::{
        Commitment, DummyOutput, InvalidMessageEvidence, MessageWitness, Nullifier,
        account::Account, program::Publication,
    };
    use sha2::{Digest as _, Sha256};

    let payer = Actor::native_balance(id(3));
    let keys = Keys::new(9);
    let receiver = Actor::native_balance(keys.regular_id());
    let context = PublicExecutionContext::new([(payer, Authority::Signer)], [payer.account_id]);
    let native = |input: &ReceiveInput| native_token::handle_message(input).unwrap();
    let mut public_script = Script::default()
        .on(payer, native)
        .actor_state(payer, &native_token::encode_balance(12));
    let transfer = RootCall {
        to: payer,
        message: borsh::to_vec(&native_token::Message::Transfer {
            to: receiver.account_id,
            amount: 7,
        })
        .unwrap(),
    };
    let issued = public_part(context.clone(), transfer, vec![], &mut public_script).unwrap();
    assert_eq!(order(&public_script), [(payer, None)]);
    assert_eq!(public_script.log[0].grants, BTreeSet::from([payer]));
    assert_eq!(public_script.offered, [(Placement::Public, 0, receiver)]);
    assert_eq!(issued.accounts[&payer.account_id].native_balance().unwrap(), 5);
    assert!(!issued.accounts.contains_key(&receiver.account_id));
    let [body]: [MessageBody; 1] = issued.async_messages.try_into().unwrap();
    let mut credit_bytes = vec![1]; // Borsh Credit variant, then its u128 LE amount.
    credit_bytes.extend_from_slice(&7_u128.to_le_bytes());
    assert_eq!(body, stored(payer, receiver, &credit_bytes));

    let previous = Account::funded(4);
    let previous_commitment = Commitment::new(&receiver.account_id, &previous);
    let previous_leaf: [u8; 32] = Sha256::digest(previous_commitment.to_byte_array()).into();
    let mut witness = keys.regular(false);
    witness.nullifier = NullifierWitness::Update {
        account: previous,
        membership_proof: (0, vec![]),
    };
    assert_eq!(witness.transition().unwrap().1, previous_leaf);
    let commitment = Publication::Clear(body.clone()).commitment();
    let message_leaf = Sha256::digest(commitment.to_byte_array());
    let root: [u8; 32] = Sha256::new()
        .chain_update(previous_leaf)
        .chain_update(message_leaf)
        .finalize()
        .into();
    let claim = MessageWitness {
        body,
        rho: None,
        membership_proof: (1, vec![previous_leaf]),
        filler: DummyOutput::default(),
    };
    let witnesses = [witness];
    let (nullifier, claimed_root) = claim.spend(&witnesses).unwrap();
    assert_eq!(claimed_root, root);
    assert_eq!(nullifier, Nullifier::for_message(&keys.nsk(), &commitment, 1));
    let mut wrong = claim.clone();
    wrong.membership_proof.0 = 0; // First catalog row is not leaf zero.
    let (other_nullifier, other_root) = wrong.spend(&witnesses).unwrap();
    assert_ne!(other_root, root);
    assert_ne!(other_nullifier, nullifier);
    wrong.membership_proof.0 = 3;
    assert!(matches!(wrong.spend(&witnesses), Err(InvalidMessageEvidence::NoncanonicalPosition)));

    // The public signer is still declared: treating the async root as a
    // fresh signed root would give it a grant and fail the input assertion.
    let mut private_script = Script::default().on(receiver, native);
    let processed = private_part(
        context, &witnesses, TransactionEntry::Async(claim.body), vec![], &mut private_script,
    )
    .unwrap();
    assert_eq!(order(&private_script), [(receiver, Some(payer))]);
    let input = &private_script.log[0];
    assert!(input.grants.is_empty());
    assert_eq!(input.message, credit_bytes);
    assert_eq!(native_token::decode_balance(&input.pre_state).unwrap(), 4);
    assert_eq!(processed.private_accounts[&receiver.account_id].native_balance().unwrap(), 11);
    assert!(processed.boundary.is_empty());
    assert!(processed.async_messages.is_empty());
    let foreign = ReceiveInput { from: Some(ENTRY), ..input.clone() };
    assert!(matches!(native_token::handle_message(&foreign),
        Err(native_token::TransferError::ForeignCredit { account_id }) if account_id == receiver.account_id));
}

// Two native publications at distinct positions fund a private send and reserve.
// This exercises witness checking and tagged core execution before outer settlement.
#[test]
fn formal_release_two_claims_then_transfer_and_fee() {
    use crate::{
        Commitment, DummyOutput, MessageWitness, Nullifier, account::Account, program::Publication,
    };
    use sha2::{Digest as _, Sha256};

    let keys = Keys::new(9);
    let payer = Actor::native_balance(keys.regular_id());
    let issuer = Actor::native_balance(id(2));
    let payee = Actor::native_balance(id(3));
    let inbox = Actor::native_balance(id(5));
    let native = |input: &ReceiveInput| native_token::handle_message(input).unwrap();
    let credit = |amount| borsh::to_vec(&native_token::Message::Credit(amount)).unwrap();
    let transfer = |to: Actor, amount| {
        borsh::to_vec(&native_token::Message::Transfer {
            to: to.account_id,
            amount,
        })
        .unwrap()
    };

    // Both issuances use the public signer, its live balance, and the canonical destination ID.
    let issue_context =
        PublicExecutionContext::new([(issuer, Authority::Signer)], [issuer.account_id]);
    let mut issue_balance = 6;
    let mut bodies = Vec::new();
    for _ in 0..2 {
        let mut script = Script::default()
            .on(issuer, native)
            .actor_state(issuer, &native_token::encode_balance(issue_balance));
        let issued = public_part(
            issue_context.clone(),
            RootCall {
                to: issuer,
                message: transfer(payer, 3),
            },
            vec![],
            &mut script,
        )
        .unwrap();
        assert_eq!(order(&script), [(issuer, None)]);
        assert_eq!(script.log[0].grants, BTreeSet::from([issuer]));
        assert_eq!(script.offered, [(Placement::Public, 0, payer)]);
        issue_balance = issued.accounts[&issuer.account_id]
            .native_balance()
            .unwrap();
        let [body]: [MessageBody; 1] = issued.async_messages.try_into().unwrap();
        assert_eq!(body, stored(issuer, payer, &credit(3)));
        bodies.push(body);
    }
    assert_eq!(issue_balance, 0);

    // The two equal published bodies occupy sibling positions 2 and 3,
    // after the payer predecessor and an unrelated note in a single tree.
    let predecessor = Account::funded(4);
    let hash_leaf =
        |commitment: Commitment| -> [u8; 32] { Sha256::digest(commitment.to_byte_array()).into() };
    let hash_pair = |left: [u8; 32], right: [u8; 32]| -> [u8; 32] {
        Sha256::new()
            .chain_update(left)
            .chain_update(right)
            .finalize()
            .into()
    };
    let payer_leaf = hash_leaf(Commitment::new(&payer.account_id, &predecessor));
    let other_leaf = hash_leaf(Commitment::new(&id(8), &Account::funded(1)));
    let commitment = Publication::Clear(bodies[0].clone()).commitment();
    let msg_leaf = hash_leaf(commitment);
    let accounts = hash_pair(payer_leaf, other_leaf);
    let messages = hash_pair(msg_leaf, msg_leaf);
    let ledger_root = hash_pair(accounts, messages);
    let mut witness = keys.regular(true);
    witness.signer_programs = BTreeSet::from([native_token::NATIVE_TOKEN_PROGRAM_ID]);
    witness.nullifier = NullifierWitness::Update {
        account: predecessor,
        membership_proof: (0, vec![other_leaf, messages]),
    };
    assert_eq!(witness.transition().unwrap().1, ledger_root);
    let witnesses = [witness];
    let mut spends = BTreeSet::new();
    let mut claims = Vec::new();
    for (position, body) in [2, 3].into_iter().zip(bodies) {
        let claim = MessageWitness {
            body,
            rho: None,
            membership_proof: (position, vec![msg_leaf, accounts]),
            filler: DummyOutput::default(),
        };
        let (nullifier, anchor) = claim.spend(&witnesses).unwrap();
        assert_eq!(anchor, ledger_root);
        assert_eq!(
            nullifier,
            Nullifier::for_message(&keys.nsk(), &commitment, position)
        );
        assert!(spends.insert(nullifier));
        claims.push(claim.body);
    }
    assert_eq!(spends.len(), 2);

    let context = public_context(vec![payee, inbox]);
    let entry = TransactionEntry::Sync(RootCall {
        to: payer,
        message: transfer(payee, 7),
    });
    let fee = FeeTransfer {
        payer: payer.account_id,
        recipient: inbox.account_id,
        amount: 2,
        refund_to: None,
        tip: 0,
    };
    let mut whole_script = Script::default()
        .on(payer, native)
        .on(payee, native)
        .on(inbox, native);
    let whole = WholeExecution::new(
        context.clone(),
        entry.clone(),
        claims.clone(),
        Some(fee),
        &witnesses,
    )
    .unwrap()
    .execute(&mut whole_script)
    .unwrap();
    assert_eq!(
        order(&whole_script),
        [
            (payer, Some(issuer)),
            (payer, Some(issuer)),
            (payer, None),
            (payee, Some(payer)),
            (payer, None),
            (inbox, Some(payer)),
        ]
    );
    assert_eq!(whole.predicted_cross_messages, [Vec::new(), Vec::new()]);

    let mut private_script = Script::default().on(payer, native);
    let private = PrivatePart::new(
        context.clone(),
        entry,
        claims,
        Some(fee),
        &witnesses,
        whole.predicted_cross_messages,
    )
    .unwrap()
    .execute(&mut private_script)
    .unwrap();
    assert_eq!(
        order(&private_script),
        [
            (payer, Some(issuer)),
            (payer, Some(issuer)),
            (payer, None),
            (payer, None),
        ]
    );
    for (input, (balance, message, grants)) in private_script.log.iter().zip([
        (4, credit(3), BTreeSet::new()),
        (7, credit(3), BTreeSet::new()),
        (10, transfer(payee, 7), BTreeSet::from([payer])),
        (3, transfer(inbox, 2), BTreeSet::from([payer])),
    ]) {
        assert_eq!(
            native_token::decode_balance(&input.pre_state).unwrap(),
            balance
        );
        assert_eq!(input.message, message);
        assert_eq!(input.grants, grants);
    }
    assert_eq!(
        private.private_accounts[&payer.account_id]
            .native_balance()
            .unwrap(),
        1
    );
    assert!(private.async_messages.is_empty());
    assert_eq!(
        private.boundary,
        [
            PrivateToPublic(delivery(payer, payee, &credit(7))),
            EndPublicSubtree,
            PrivateToPublic(delivery(payer, inbox, &credit(2))),
            EndPublicSubtree,
        ]
    );

    // Replay uses only the proven boundary and its own public account state.
    let mut public_script = Script::default().on(payee, native).on(inbox, native);
    let public = PublicPart::new(context, None, private.boundary)
        .unwrap()
        .execute(&mut public_script)
        .unwrap();
    assert_eq!(
        order(&public_script),
        [(payee, Some(payer)), (inbox, Some(payer))]
    );
    for (input, amount) in public_script.log.iter().zip([7, 2]) {
        assert!(input.grants.is_empty());
        assert_eq!(input.message, credit(amount));
        assert_eq!(native_token::decode_balance(&input.pre_state).unwrap(), 0);
    }
    assert_eq!(
        public.accounts[&payee.account_id].native_balance().unwrap(),
        7
    );
    assert_eq!(
        public.accounts[&inbox.account_id].native_balance().unwrap(),
        2
    );
    assert!(!public.accounts.contains_key(&payer.account_id));
    assert_eq!(public.accounts, whole.public.accounts);
    assert!(public.async_messages.is_empty());
}
