import SettlementValue

/-! # Reserve, charge, and refund at the zone boundary

The zone supplies a reserve, actual charge, proven tip, effective refund
destination (after recovery lookup), and a strict dust threshold. A refund
uses an immediate public credit or a uniquely positioned pending private one.
Revenue is exported at collection. Until then it remains a fee-inbox holding.
-/
set_option autoImplicit false
namespace LEE.Settlement.Value.Fees
variable {A E : Type}

inductive Destination (A : Type) where
  | public (a : A)
  | hidden (a : A)
  deriving DecidableEq, Repr

structure Distribution (A : Type) where
  base : Nat
  tip : Nat
  refund : Option (Destination A × Nat)
  deriving DecidableEq, Repr

def Distribution.revenue (q : Distribution A) := q.base + q.tip

def Distribution.refundAmount (q : Distribution A) := (q.refund.map Prod.snd).getD 0

def quote (reserve actual tip dust : Nat) (target : Option (Destination A)) :
    Option (Distribution A) :=
  if actual + tip ≤ reserve then
    let surplus := reserve - (actual + tip)
    match target with
    | some dst => if dust < surplus then some ⟨actual,tip,some (dst,surplus)⟩
                  else some ⟨actual,tip + surplus,none⟩
    | none => some ⟨actual,tip + surplus,none⟩
  else none

theorem quote_split {reserve actual tip dust target} {q : Distribution A}
    (priced : quote reserve actual tip dust target = some q) :
    q.base = actual ∧ q.revenue + q.refundAmount = reserve := by
  unfold quote at priced
  split at priced <;> rename_i balance
  · cases target with
    | none =>
      cases priced
      simp [Distribution.revenue, Distribution.refundAmount]
      omega
    | some dst =>
      by_cases worth : dust < reserve - (actual + tip)
      all_goals simp only [worth, if_true, if_false] at priced
      all_goals cases priced; simp [Distribution.revenue, Distribution.refundAmount]; omega
  · contradiction

def Distribution.ops (q : Distribution A) : List (Op A) :=
  match q.refund with
  | none => [.collectFee q.revenue]
  | some (.public a,n) => [.transfer .promoted .feeInbox (.public a) n,.collectFee q.revenue]
  | some (.hidden a,n) => [.transfer .deferred .feeInbox (.hidden a) n,.collectFee q.revenue]

noncomputable def Distribution.post (q : Distribution A) (free : Funds A) (slots : List (Option (Credit A))) :
    Inventory A :=
  match q.refund with
  | none => ⟨free,slots⟩
  | some (.public a,n) => ⟨free + Finsupp.single (.public a) n,slots⟩
  | some (.hidden a,n) => ⟨free,slots ++ [some ⟨.feeInbox,.hidden a,n⟩]⟩

/-- The receiver balances and pending list in the output are fixed by the
quote. The reserve was a funded fee-inbox balance, disjoint from ordinary
public balances. Every permitted quote has an actual run of native steps. -/
theorem apply_quote (grant : Holding A → Prop) (inbox : grant .feeInbox)
    (free : Funds A) (slots : List (Option (Credit A))) {reserve actual tip dust target} {q : Distribution A}
    (priced : quote reserve actual tip dust target = some q) :
    Run grant ⟨free + Finsupp.single .feeInbox reserve,slots⟩ q.ops (q.post free slots) := by
  have eq := (quote_split priced).2
  obtain ⟨base,tip,refund⟩ := q
  cases refund with
  | none =>
    simp [Distribution.revenue, Distribution.refundAmount] at eq
    subst reserve
    exact .cons .collect .nil
  | some pair =>
    obtain ⟨dst,n⟩ := pair
    simp [Distribution.revenue, Distribution.refundAmount] at eq
    subst reserve
    rw [Finsupp.single_add, ← add_assoc]
    cases dst with
    | public a =>
      apply Run.cons (Step.promote inbox)
      have swap : free + Finsupp.single .feeInbox (base + tip) + Finsupp.single (.public a) n =
          free + Finsupp.single (.public a) n + Finsupp.single .feeInbox (base + tip) := add_right_comm ..
      rw [swap]
      exact .cons .collect .nil
    | hidden => exact .cons (.defer inbox) (.cons .collect .nil)

theorem exported_ops (q : Distribution A) : exported q.ops = q.revenue := by
  obtain ⟨base,tip,r⟩ := q
  cases r with
  | none => simp [Distribution.ops, exported, outflow]
  | some pair => obtain ⟨dst,n⟩ := pair; cases dst <;> simp [Distribution.ops, exported, outflow]

/-- A proof-funded fallback transfers the payer's reserve to fee custody and
settles it from this predecessor. No attempted application work is an input. -/
theorem funded_fallback (grant : Holding A → Prop) (inbox : grant .feeInbox)
    (free : Funds A) (slots : List (Option (Credit A))) (payer : A) (auth : grant (.hidden payer)) (cause : E)
    {reserve actual tip dust target} {q : Distribution A} (priced : quote reserve actual tip dust target = some q) :
    Settles grant ⟨free + Finsupp.single (.hidden payer) reserve,slots⟩
      (.reverted cause (.transfer .promoted (.hidden payer) .feeInbox reserve :: q.ops)) (q.post free slots) :=
  .reverted (.cons (.promote auth) (apply_quote grant inbox free slots priced))

/-- In the native model a deferred reserve becomes spendable in fee custody
only when its occurrence is redeemed. LEZ's same-diff fee-inbox increase
requires the immediate credit for a reserved transaction. -/
theorem deferred_reserve (grant : Holding A → Prop) (free : Funds A) (slots : List (Option (Credit A)))
    (payer : Holding A) (n : Nat) (allowed : grant payer) :
    Run grant ⟨free + Finsupp.single payer n,slots⟩
      [.transfer .deferred payer .feeInbox n,.claim slots.length]
      ⟨free + Finsupp.single .feeInbox n,slots ++ [none]⟩ := by
  apply Run.cons (Step.defer allowed)
  have live : (slots ++ [some (⟨payer,.feeInbox,n⟩ : Credit A)])[slots.length]? = some (some ⟨payer,.feeInbox,n⟩) := by simp
  have claim := Step.claim (authorized := grant) (s := ⟨free,slots ++ [some ⟨payer,.feeInbox,n⟩]⟩) live
  apply Run.cons claim
  simpa using (Run.nil (grant := grant) (s := (⟨free + Finsupp.single .feeInbox n,slots ++ [none]⟩ : Inventory A)))

end LEE.Settlement.Value.Fees
