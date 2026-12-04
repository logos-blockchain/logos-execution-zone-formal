import PreparedCollection
import PreparedAccount

/-! # Collection from an opened payer note

A proof fee opens its payer's predecessor on the ledger with the checks of a
main-branch account update. Validation and application use the same head. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement.Collection
open SettlementAtomicity hiding settle
open FeeAgreement (assessedMain)
open SpendBinding (Commitment Digest Preimage)
open NativeCreditWire (readBalance)

/-- An offered proof fee opens the original payer cell at a historical position
of the given leaves, and its spend is that opening's nullifier and anchor. -/
def OpenedOffer (hash : Preimage → Nat) (rootId : Digest → Nat) (key : Nat) (terms : Terms)
    (program : WorkStack.Actor → Nat) (p : Preparation) (env : Envelope) (leaves : List Commitment) : Prop :=
  AdmittedOffer terms program p env ∧ ∀ fb, env.fallback = some fb → ∃ w : AccountUpdate.Opening,
    (leaves.take w.prefixLength).length ≤ 2 ^ w.siblings.length ∧
    SpendBinding.verify (.account terms.payer.owner w.previous) w.position w.siblings = some (w.anchor leaves) ∧
    readBalance w.previous.data = some terms.payer.preBalance ∧
    terms.payer.spend = (AccountUpdate.nullifier hash key terms.payer.owner w,rootId (w.anchor leaves))

private theorem specified_data (s : SettlementAtomicity.Ledger) (d : Diff) (a : Nat) :
    ((specifiedAccount s d a).getD {}).data = (((d.writes.lookup a).orElse fun _ => s.accounts a).getD {}).data := by
  unfold specifiedAccount
  generalize (d.writes.lookup a).orElse (fun _ => s.accounts a) = start
  generalize d.signers = signers
  induction signers generalizing start with
  | nil => rfl
  | cons signer rest ih => obtain ⟨n,k⟩ := signer; rw [List.foldl_cons,ih]; dsimp only; split <;> rfl

/-- The debited note occurs on the ledger at the opened position. Its successor
is the next leaf and its nullifier is newly spent. -/
theorem collected_fee_at_head {hash rootId key terms program g root head limit p env cause fb final events}
    (fixed : p.Valid g) (offer : OpenedOffer hash rootId key terms program p env head.leaves)
    (admit : env.admission = none)
    (failed : .error cause ∈ assessedMain program g head p env (p.initial.state,head.accounts))
    (presented : env.fallback = some fb)
    (collected : .reverted cause.detail (final,events) ∈ ReplaySettlement.settle program g root head head limit p env) :
    ∃ w : AccountUpdate.Opening,
      head.leaves[w.position]? = some (.account terms.payer.owner w.previous) ∧
      readBalance w.previous.data = some terms.payer.preBalance ∧
      p.initial.state terms.payer.owner = terms.payer.preBalance ∧
      terms.amount ≤ terms.payer.preBalance ∧
      final.leaves[head.leaves.length]? = some fb.commitment ∧
      fb.commitment = .account terms.payer.owner
        ⟨terms.payer.nextNonce,terms.encode (terms.payer.preBalance-terms.amount) terms.payer.otherPreData⟩ ∧
      AccountUpdate.nullifier hash key terms.payer.owner w ∉ head.spent ∧
      final.spent = AccountUpdate.nullifier hash key terms.payer.owner w :: head.spent ∧
      ((final.accounts fb.crossing.recipient).getD {}).data =
        (nativeRecipient head fb.crossing).data + fb.crossing.amount := by
  obtain ⟨admitted,opened⟩ := offer
  obtain ⟨built,opening⟩ := admitted fb presented
  obtain ⟨enough,spend,note,_⟩ := feeOnly_output built
  obtain ⟨w,_,path,initial,nullified⟩ := opened fb presented
  rcases (collected_iff fixed admitted admit failed).mp collected with ⟨absent,_⟩ | ⟨_,offered,_,_,applied⟩
  · rw [presented] at absent; contradiction
  obtain rfl := Option.some.inj (presented.symm.trans offered)
  have atPrefix := (SpendBinding.membership_binds_position path).1
  have atHead : head.leaves[w.position]? = some (.account terms.payer.owner w.previous) := by
    rw [← List.take_append_drop w.prefixLength head.leaves]
    obtain ⟨within,_⟩ := List.getElem?_eq_some_iff.mp atPrefix
    exact (List.getElem?_append_left within).trans atPrefix
  have spent : fb.spend.1 = AccountUpdate.nullifier hash key terms.payer.owner w := by rw [spend,nullified]
  refine ⟨w,atHead,initial,opening,enough,?_,note,?_,?_,?_⟩
  · simp [applied.leaves,logSuffix,feeDiff]
  · exact spent ▸ ((preflight_spends applied.checked).2 _ (List.mem_singleton_self _)).1
  · simp [applied.spent,feeDiff,spent]
  · rw [applied.accounts,specified_data]
    unfold feeDiff creditWrites
    split
    · rename_i same; simp [same,creditedAccount]
    · simp [creditedAccount]

end LEE.V041.ReplaySettlement.Collection
