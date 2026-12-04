import SettlementAtomicity

/-! A two-note transaction stages a public write and then fails. The fee
recipient is also a signer, so applying its key rotation before the write,
or replaying the fee on top of the main write, changes the asserted result. -/
set_option autoImplicit false
namespace LEE.V041.SettlementAtomicity.Examples
open SpendBinding (Commitment)

private def encode (balance : Nat) (rest : List UInt8) := balance.toUInt8 :: rest
private def note (owner nonce balance : Nat) (rest : List UInt8) : Commitment :=
  .account owner ⟨nonce,encode balance rest⟩
private def originals := [note 10 2 12 [40],note 20 6 8 [50]]
private def initial : Ledger := {
  accounts := fun a => if a = 5 then some ⟨7,4,70⟩ else none
  leaves := originals
  registered := originals
  roots := [2]}

private def payer : Payer := ⟨10,(11,2),3,12,[40]⟩
private def crossing : Credit := ⟨99,5,3⟩
private def feeNote := note 10 3 9 [40]
private def appNotes := [note 10 3 4 [41],note 20 7 16 [51]]
private def msg (byte : UInt8) : Publication := ⟨⟨(5,0),(88,0),[byte]⟩,none⟩

private def writeMain : Invocation :=
  ⟨5,fun _ => .ok {data := 100, events := [91], published := [msg 11]}⟩
private def checkThenFail : Invocation :=
  ⟨5,fun account => if account.data = 100 then .error (.chargeable 9) else .error (.structural 8)⟩

private def tx : Tx :=
  withPayer {signers := [(5,77)], main := [writeMain,checkThenFail],
             journal := {notes := appNotes, bindings := [(88,800),(99,900)], privatePublished := [msg 12]}}
    [] [(22,2)] payer encode 5 3 [⟨90,5,3⟩,crossing]

/-- The main prefix really stages an account, a public event and a publication;
its failing successor reads the staged data. The fallback picks the final
matching credit and spends the payer's main predecessor at its original root. -/
theorem staged_then_failed :
    (execute initial {} tx.main).1.writes = [(5,⟨100,4,70⟩)] ∧
    (execute initial {} tx.main).1.events = [91] ∧
    (execute initial {} tx.main).1.published = [msg 11] ∧
    (execute initial {} tx.main).2 = some (.chargeable 9) ∧
    tx.fallback = some ⟨(11,2),feeNote,crossing⟩ := by decide

private def rootOf (leaves : List Commitment) := leaves.length

theorem fee_only_from_original :
    match settle rootOf initial initial (nativeCredit 20) tx with
    | .reverted (.chargeable 9) (after,events) =>
      after.accounts 5 = some ⟨10,5,77⟩ ∧
      after.leaves = originals ++ [feeNote] ∧ after.registered = feeNote :: originals ∧
      after.spent = [11] ∧ after.bindings 99 = some 900 ∧ after.bindings 88 = none ∧
      after.publications = [] ∧ events = [] ∧ after.roots = [3,2]
    | _ => False := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem signer_only_external :
    match settle rootOf initial initial (nativeCredit 20) {tx with fallback := none, externalFee := true} with
    | .reverted (.chargeable 9) (after,events) =>
      after.accounts 5 = some ⟨7,5,77⟩ ∧ after.leaves = originals ∧
      after.spent = [] ∧ after.bindings 99 = none ∧ after.bindings 88 = none ∧
      after.publications = [] ∧ events = []
    | _ => False := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The main branch commits the two private notes and both nullifiers. Its live
public publication precedes its proven private one after both notes, at 4 and 5. -/
theorem main_receipt_and_positions :
    match settle rootOf initial initial (nativeCredit 20) {tx with main := [writeMain]} with
    | .main (after,events) =>
      after.accounts 5 = some ⟨100,5,77⟩ ∧
      after.leaves = originals ++ appNotes ++ [(msg 11).commitment,(msg 12).commitment] ∧
      after.spent = [11,22] ∧ after.publications = [(4,msg 11),(5,msg 12)] ∧
      after.bindings 99 = some 900 ∧ after.bindings 88 = some 800 ∧ events = [91]
    | _ => False := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A validly constructed fee-only note cannot force an overflowing public
credit to settle. An otherwise accepted fallback cannot be applied twice. -/
theorem fallback_rejected_in_validation_or_application :
    settle rootOf initial initial (nativeCredit 8) tx = .rejected .creditOverflow ∧
    settle rootOf initial {initial with spent := [11]} (nativeCredit 20) tx =
      .rejected (.spentNullifier 11) ∧
    settle rootOf {initial with registered := feeNote :: originals} initial (nativeCredit 20) tx =
      .rejected .staleCommitment := ⟨rfl,rfl,rfl⟩

private def changedHead : Ledger :=
  {initial with accounts := fun a => if a = 5 then some ⟨70,9,80⟩ else none}

private def zeroFee (recipient : Nat) : Tx :=
  {tx with fallback := feeOnly encode payer recipient 0 [⟨99,recipient,0⟩]}

/-- The fee validation read 7 and computed 7. It omits an unchanged existing
recipient, so application retains the later balance of 70 and advances the
live signer nonce from 9. A new zero-balance recipient is still registered. -/
theorem zero_credit_across_heads :
    (match settle rootOf initial changedHead (nativeCredit 20) (zeroFee 5) with
     | .reverted (.chargeable 9) (after,_) => after.accounts 5 = some ⟨70,10,77⟩
     | _ => False) ∧
    (match settle rootOf initial initial (nativeCredit 20) (zeroFee 55) with
     | .reverted (.chargeable 9) (after,_) => initial.accounts 55 = none ∧ after.accounts 55 = some {}
     | _ => False) := ⟨rfl,rfl,rfl⟩

/-- A temporary write to 100 restored to 7 is absent from the selected diff.
It still emitted its public event and publications. Applying on the later
head keeps its account data and rotates the live signer. -/
theorem restored_main_write_across_heads :
    match settle rootOf initial changedHead (nativeCredit 20)
      {tx with main := [writeMain,⟨5,fun old =>
        if old.data = 100 then .ok {data := 7} else .error (.structural 6)⟩]} with
    | .main (after,events) => after.accounts 5 = some ⟨70,10,77⟩ ∧ events = [91] ∧
        after.publications = [(4,msg 11),(5,msg 12)]
    | _ => False := ⟨rfl,rfl,rfl⟩

private def noNewBinding : Tx :=
  {tx with main := [writeMain], fallback := none, externalFee := true,
           journal := {tx.journal with bindings := [], privatePublished := []}}

/-- The same missing clear-publication binding causes a chargeable selection
failure and an invalid-input application failure, depending on which head lacks it. -/
theorem missing_binding_at_different_phases :
    (match settle rootOf initial initial (nativeCredit 20) noNewBinding with
     | .reverted (.unbound 88) (after,events) => after.accounts 5 = some ⟨7,5,77⟩ ∧ events = []
     | _ => False) ∧
    settle rootOf {initial with bindings := fun a => if a = 88 then some 800 else none}
      initial (nativeCredit 20) noNewBinding = .rejected (.unboundAtApply 88) ∧
    Fault.charged (.unboundAtApply 88) = false := ⟨⟨rfl,rfl⟩,rfl,rfl⟩

end LEE.V041.SettlementAtomicity.Examples
