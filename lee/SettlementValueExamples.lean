import SettlementValueFees

/-! # Refund custody and publication identity checks -/
set_option autoImplicit false
namespace LEE.Settlement.Value.Examples
open Fees

private abbrev payer : Holding Nat := .hidden 1
private abbrev merchant : Holding Nat := .public 8
private abbrev refundee : Holding Nat := .hidden 3
private def grant (a : Holding Nat) : Prop := a = payer ∨ a = .feeInbox
private def old : Credit Nat := ⟨payer,.hidden 2,40⟩
private def refund : Credit Nat := ⟨.feeInbox,refundee,27⟩
private noncomputable def free : Funds Nat := Finsupp.single merchant 9
private noncomputable def pre : Inventory Nat := ⟨free + Finsupp.single payer 40,[]⟩
private noncomputable def staged : Inventory Nat := ⟨free,[some old]⟩
private def selection : Distribution Nat := ⟨10,3,some (.hidden 3,27)⟩
private def feeOps : List (Op Nat) :=
  [.transfer .promoted payer .feeInbox 40,.transfer .deferred .feeInbox refundee 27,.collectFee 13]
private noncomputable def reverted : Inventory Nat := ⟨free,[some refund]⟩
private noncomputable def redeemed : Inventory Nat := ⟨free + Finsupp.single refundee 27,[none]⟩

/-- Main staged a 40-unit payment; the selected fee fallback instead commits a
13-unit outflow and a new 27-unit pending refund from the original inventory.
The unrelated public holder retains 9 and neither branch counts a receipt. -/
theorem rollback_and_redeem :
    Step grant pre (.transfer .deferred payer (.hidden 2) 40) staged ∧
    Settles grant pre (.reverted "replay failed" feeOps) reverted ∧
    Settles grant pre (.rejected "fallback rejected" : Outcome String (List (Op Nat))) pre ∧
    Step grant reverted (.claim 0) redeemed ∧ total pre = 49 ∧ total reverted = 36 ∧ total redeemed = 36 := by
  refine ⟨.defer (.inl rfl),?_,.rejected,.claim (cr := refund) rfl,?_,?_,?_⟩
  · exact funded_fallback grant (.inr rfl) free [] 1 (.inl rfl) "replay failed"
      (reserve := 40) (actual := 10) (tip := 3) (dust := 2) (target := some (.hidden 3)) (q := selection) rfl
  all_goals simp [total,pre,reverted,redeemed,free,pending,refund]

/-- Reusing the speculative state for fallback would attempt a second debit
against a now-empty payer. The committed slot is bound to the refundee; it
cannot be redeemed again even after arbitrary intervening native operations. -/
theorem wrong_predecessor_and_duplicate_claim :
    (∀ post, ¬ Run grant staged feeOps post) ∧
    (∀ ops post, Run grant redeemed ops post → (.claim 0 : Op Nat) ∉ ops) := by
  constructor
  · intro post run
    cases run with
    | cons move _ =>
      have funds := move.transfer_funded.2
      simp [staged,free,payer,merchant,Finsupp.single_apply] at funds
  · exact fun _ _ run => run.no_claim_of_spent (by rfl)

/-- The public refund changes its public destination immediately. The same
surplus at the strict dust threshold, or with no recoverable target, remains
entirely in revenue. A quote below actual plus tip is rejected. -/
theorem public_refund_and_dust :
    Run grant (⟨free + Finsupp.single .feeInbox 40,[]⟩ : Inventory Nat)
      [.transfer .promoted .feeInbox (.public 4) 27,.collectFee 13]
      ⟨free + Finsupp.single (.public 4) 27,[]⟩ ∧
    quote 40 10 3 27 (some (.public 4)) = some (⟨10,30,none⟩ : Distribution Nat) ∧
    quote 40 10 3 2 none = some (⟨10,30,none⟩ : Distribution Nat) ∧
    quote 12 10 3 2 (some (.public 4) : Option (Destination Nat)) = none := by
  refine ⟨?_,rfl,rfl,rfl⟩
  exact apply_quote grant (.inr rfl) free [] (reserve := 40) (actual := 10) (tip := 3)
    (dust := 2) (target := some (.public 4)) (q := ⟨10,3,some (.public 4,27)⟩) rfl

/-- Two equal native credit bodies at distinct positions are each redeemable.
This checks the identity distinction against actual debits, claims, and balances. -/
theorem two_equal_credits :
    let money := Finsupp.single payer 7
    let paid := Finsupp.single merchant 7
    let send := Op.transfer .deferred payer merchant 7
    Run grant ⟨money + money,[]⟩ [send,send,.claim 1,.claim 0] ⟨paid + paid,[none,none]⟩ := by
  dsimp only
  apply Run.cons (Step.defer (.inl rfl))
  have again := Step.defer (authorized := grant) (free := (0 : Funds Nat)) (src := payer)
    (dst := merchant) (n := 7) (slots := [some ⟨payer,merchant,7⟩]) (.inl rfl)
  simp only [zero_add] at again
  apply Run.cons again
  apply Run.cons (Step.claim (cr := ⟨payer,merchant,7⟩) rfl)
  apply Run.cons (Step.claim (cr := ⟨payer,merchant,7⟩) rfl)
  simpa only [zero_add] using (Run.nil (grant := grant) (s :=
    (⟨Finsupp.single merchant 7 + Finsupp.single merchant 7,[none,none]⟩ : Inventory Nat)))

end LEE.Settlement.Value.Examples
