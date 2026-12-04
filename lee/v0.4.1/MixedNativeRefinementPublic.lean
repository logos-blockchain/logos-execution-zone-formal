import MixedNativeRefinementAlignment
import MixedNativeSettlement

/-! The selected public diff and the ideal public holdings on a common head. -/
set_option autoImplicit false
namespace LEE.V041.MixedNativeRefinement
open SettlementAtomicity (Applied PublicAccount netWrites creditedAccount nativeRecipient creditWrites)
open SettlementNativeFee (publicBalance)
open MixedNative (Terms Prepared mainDiff fallbackDiff publicStage)
open Settlement.PublicationInventory (State addGaps promote redeem)
open Settlement.PrivateValue (Input main fallback pay claimed debit)
open Settlement.Value (Holding)

private theorem effective_net (s : SettlementAtomicity.Ledger) (xs : List (Nat × PublicAccount)) (addr : Nat) :
    ((netWrites s xs).lookup addr).orElse (fun _ => s.accounts addr) =
    (xs.lookup addr).orElse (fun _ => s.accounts addr) := by
  rw [SettlementAtomicity.netWrites_lookup]
  cases found : xs.lookup addr with
  | none => rfl
  | some v => by_cases same : s.accounts addr = some v <;> simp [same]

private theorem main_funds (s : State Nat) (who : Nat) (t : Terms) (a b : Input) (k : Holding Nat)
    (outside : k ≠ .hidden who) :
    (main s (terms who t) a b).funds k = s.funds k +
      (if .public t.recipient = k then t.send.val else 0) + (if .feeInbox = k then t.reserve.val else 0) := by
  simp [main,pay,claimed,debit,addGaps,promote,redeem,Settlement.PrivateValue.Input.credit,terms,
    Finsupp.coe_update,Finsupp.single_apply,outside,Ne.symm outside]

private theorem fallback_funds (s : State Nat) (who : Nat) (t : Terms) (k : Holding Nat)
    (outside : k ≠ .hidden who) :
    (fallback s (terms who t)).funds k = s.funds k + (if .feeInbox = k then t.reserve.val else 0) := by
  simp [fallback,pay,debit,addGaps,promote,terms,Finsupp.coe_update,Finsupp.single_apply,outside]

/-- Every public address agrees after both native credits. The separately
represented fee inbox keeps its entire credited value in fee custody. -/
theorem public_main {root head rank p final events who} {t : Terms} {s : State Nat} {a b : Input}
    (prior : PublicBalances t.inbox head s)
    (applied : Applied root head (mainDiff head rank p) final events)
    (business : p.st.business = ⟨who,t.recipient,t.send.val⟩)
    (fee : p.st.fee = ⟨who,t.inbox,t.reserve.val⟩) (distinct : t.recipient ≠ t.inbox) :
    PublicBalances t.inbox final (main s (terms who t) a b) := by
  constructor
  · intro addr
    rw [SettlementNativeFee.balance_after applied]
    change _ = (((netWrites head (publicStage head p).writes).lookup addr).orElse
      (fun _ => head.accounts addr) |>.getD {}).data
    rw [effective_net]
    have before := prior.1 addr
    by_cases inbox : addr = t.inbox
    · subst addr
      simp only [if_true] at before ⊢
      rw [main_funds _ _ _ _ _ _ (by simp)]
      simpa [publicStage,fee,creditedAccount,nativeRecipient,publicBalance] using
        congrArg (· + t.reserve.val) before
    · simp only [if_neg inbox] at before ⊢
      rw [main_funds _ _ _ _ _ _ (by simp)]
      by_cases recipient : addr = t.recipient
      · subst addr
        simpa [publicStage,fee,business,List.lookup,beq_eq_false_iff_ne.mpr inbox,
          creditedAccount,nativeRecipient,publicBalance] using congrArg (· + t.send.val) before
      · simpa [publicStage,fee,business,List.lookup,beq_eq_false_iff_ne.mpr inbox,
          beq_eq_false_iff_ne.mpr recipient,Ne.symm recipient,publicBalance] using before
  · rw [main_funds _ _ _ _ _ _ (by simp)]
    simpa [distinct] using prior.2

/-- Fee-only application credits the designated custody holding and preserves
the entire public business balance and all other public balances. -/
theorem public_fallback {root head p final events who} {t : Terms} {s : State Nat}
    (prior : PublicBalances t.inbox head s)
    (applied : Applied root head (fallbackDiff head p) final events)
    (fee : p.st.fee = ⟨who,t.inbox,t.reserve.val⟩) :
    PublicBalances t.inbox final (fallback s (terms who t)) := by
  constructor
  · intro addr
    rw [SettlementNativeFee.balance_after applied]
    have net : (fallbackDiff head p).writes =
        netWrites head [(p.st.fee.recipient,creditedAccount head p.st.fee)] := by
      simp [fallbackDiff,creditWrites,netWrites]
    rw [net,effective_net]
    have before := prior.1 addr
    by_cases inbox : addr = t.inbox
    · subst addr
      simp only [if_true] at before ⊢
      rw [fallback_funds _ _ _ _ (by simp)]
      simpa [fee,creditedAccount,nativeRecipient,publicBalance] using congrArg (· + t.reserve.val) before
    · simp only [if_neg inbox] at before ⊢
      rw [fallback_funds _ _ _ _ (by simp)]
      simpa [fee,List.lookup,beq_eq_false_iff_ne.mpr inbox,publicBalance] using before
  · rw [fallback_funds _ _ _ _ (by simp)]
    simpa using prior.2

end LEE.V041.MixedNativeRefinement
