import SettlementAtomicity
import NativeLedgerBalance
import SettlementValue

/-! # The native reserve in a selected and applied proof-funded revert

Only two balances are projected: the open private payer and the public fee
inbox. Native decoding of the symbolic account-data setter is explicit.
The statement uses the same validation and application head. The fee inbox
is a distinct holding; collecting revenue and routing refunds occur later.
-/
set_option autoImplicit false
namespace LEE.V041.SettlementNativeFee
open SettlementAtomicity
open LEE.Settlement.Value (Holding Inventory Step)

/-- The public address is designated as fee custody by the caller. This
projection includes no other public accounts or private commitments. -/
noncomputable def pairInventory (payer balance inbox : Nat) : Inventory Nat :=
  ⟨Finsupp.single .feeInbox inbox + Finsupp.single (.hidden payer) balance,[]⟩

private theorem pair_transfer {owner old reserve before after : Nat} (funded : reserve ≤ old)
    (credited : after = before + reserve) :
    Step (fun holder => holder = .hidden owner) (pairInventory owner old before)
      (.transfer .promoted (.hidden owner) .feeInbox reserve) (pairInventory owner (old-reserve) after) := by
  let rest := Finsupp.single (Holding.feeInbox : Holding Nat) before + Finsupp.single (.hidden owner) (old-reserve)
  have paid := Step.promote (authorized := fun holder => holder = .hidden owner)
    (free := rest) (slots := []) (src := .hidden owner) (dst := .feeInbox) (n := reserve) rfl
  have input : rest + Finsupp.single (.hidden owner) reserve = (pairInventory owner old before).funds := by
    simp only [rest,pairInventory,add_assoc,← Finsupp.single_add,Nat.sub_add_cancel funded]
  have output : rest + Finsupp.single .feeInbox reserve = (pairInventory owner (old-reserve) after).funds := by
    rw [credited]
    simp only [rest,pairInventory,Finsupp.single_add]
    ac_rfl
  rwa [input,output] at paid

/-- The authenticated native fallback in the selector/apply model has exactly
the paired reserve move of the native inventory. The successor note keeps the
payer's owner and successor nonce. Its decoded balance and the inbox balance
come from the recorded successful settlement.

Private evidence identifying the opening and its predecessor is external to
this two-balance projection. The fallback sender presentation can differ from
the payer's canonical owner. -/
theorem accepted_reserve {r pre tx err fb final xs limit encode payer inbox reserve credits}
    (decode : List UInt8 → Option Nat)
    (payerFits : payer.preBalance ≤ limit)
    (codec : ∀ n ≤ limit, decode (encode n payer.otherPreData) = some n)
    (built : feeOnly encode payer inbox reserve credits = some fb)
    (admitted : tx.admission = none) (failed : mainTrial pre tx = .error err) (charged : err.charged = true)
    (chosen : tx.fallback = some fb) (fresh : fb.commitment ∉ pre.registered)
    (fits : publicBalance pre inbox + reserve ≤ limit)
    (accepted : settle r pre pre (nativeCredit limit) tx = .reverted err (final,xs)) :
    ∃ bytes privateAfter,
      final.leaves = pre.leaves ++ [.account payer.owner ⟨payer.nextNonce,bytes⟩] ∧
      decode bytes = some privateAfter ∧ privateAfter + reserve = payer.preBalance ∧
      publicBalance final inbox = publicBalance pre inbox + reserve ∧
      Step (fun holder => holder = .hidden payer.owner)
        (pairInventory payer.owner payer.preBalance (publicBalance pre inbox))
        (.transfer .promoted (.hidden payer.owner) .feeInbox reserve)
        (pairInventory payer.owner privateAfter (publicBalance final inbox)) ∧
      privateAfter + publicBalance final inbox = payer.preBalance + publicBalance pre inbox := by
  obtain ⟨funded,_,note,found⟩ := feeOnly_output built
  have matched : fb.crossing.recipient = inbox ∧ fb.crossing.amount = reserve := by
    simpa using List.find?_some found
  have bound : (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit := by
    simpa [nativeRecipient,publicBalance,matched.1,matched.2] using fits
  have applied := (native_fee_revert_iff admitted failed charged chosen fresh bound).mp accepted
  have actual := balance_after applied fb.crossing.recipient
  have paidRecipient : publicBalance final fb.crossing.recipient = (creditedAccount pre fb.crossing).data := by
    change publicBalance final fb.crossing.recipient =
      ((((creditWrites pre fb.crossing).lookup fb.crossing.recipient).orElse
        (fun _ => pre.accounts fb.crossing.recipient)).getD {}).data at actual
    unfold creditWrites at actual
    split at actual
    · rename_i unchanged
      simpa [unchanged] using actual
    · simpa using actual
  have payment : publicBalance final inbox = publicBalance pre inbox + reserve := by
    simpa [creditedAccount,publicBalance,nativeRecipient,matched.1,matched.2] using paidRecipient
  refine ⟨_,payer.preBalance - reserve,?_,codec _ ((Nat.sub_le ..).trans payerFits),
    Nat.sub_add_cancel funded,payment,pair_transfer funded payment,?_⟩
  · simpa [logSuffix,note] using applied.leaves
  · omega

end LEE.V041.SettlementNativeFee
