import SettlementValue

/-! # Eventual redemption of an available native credit

A turn offers at most one admissible native operation. Idle turns and refused
operations leave the inventory unchanged. Fairness speaks about submission
and inclusion at this interface. A network submission or a claim without the
recipient's evidence need not reach the interface.
-/
set_option autoImplicit false
namespace LEE.Settlement.Value
variable {A : Type}

inductive Turn (grant : Holding A → Prop) (s : Inventory A) :
    Option (Op A) → Option (Op A) → Inventory A → Prop where
  | idle : Turn grant s none none s
  | refused {op} : (¬ ∃ t, Step grant s op t) → Turn grant s (some op) none s
  | committed {op t} : Step grant s op t → Turn grant s (some op) (some op) t

namespace Turn
variable {grant : Holding A → Prop} {s t : Inventory A} {offered applied : Option (Op A)}
    {k : Nat} {cr : Credit A} (turn : Turn grant s offered applied t)
include turn

private theorem step_of_claim (done : applied = some (.claim k)) : Step grant s (.claim k) t := by
  subst applied
  cases turn with | committed move => exact move

private theorem live_next (old : s.slots[k]? = some (some cr))
    (other : applied ≠ some (.claim k)) : t.slots[k]? = some (some cr) := by
  cases turn with
  | idle | refused => exact old
  | committed move => exact move.preserve_live old (fun eq => other (congrArg some eq))

private theorem spent_next (old : s.slots[k]? = some none) : t.slots[k]? = some none := by
  cases turn with
  | idle | refused => exact old
  | committed move => exact move.preserve_spent old

private theorem offered_claim (offer : offered = some (.claim k))
    (live : ∃ c, s.slots[k]? = some (some c)) : applied = some (.claim k) := by
  subst offered
  cases turn with
  | refused disabled => exact False.elim (disabled (claim_enabled_iff.mpr live))
  | committed => rfl

end Turn

structure Schedule (A : Type) where
  state : Nat → Inventory A
  grant : Nat → Holding A → Prop
  offered : Nat → Option (Op A)
  applied : Nat → Option (Op A)
  valid : ∀ i, Turn (grant i) (state i) (offered i) (applied i) (state (i + 1))

namespace Schedule
variable (tr : Schedule A) {start i j k : Nat} {cr : Credit A}

/-- A continuously redeemable position eventually gets a claim opportunity.
This premise mentions only the offered operation and the state before it. -/
def FairFor (k : Nat) : Prop :=
  ∀ start, (∀ i, start ≤ i → ∃ c, (tr.state i).slots[k]? = some (some c)) →
    ∃ i, start ≤ i ∧ tr.offered i = some (.claim k)

theorem claim_unique (first : tr.applied i = some (.claim k))
    (second : tr.applied j = some (.claim k)) : i = j := by
  suffices once : ∀ a b, a < b → tr.applied a = some (.claim k) → tr.applied b ≠ some (.claim k) by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact False.elim (once i j lt first second)
    · exact eq
    · exact False.elim (once j i gt second first)
  intro a b lt accept again
  have spent : ∀ n, a+1 ≤ n → (tr.state n).slots[k]? = some none := by
    intro n le
    induction n, le using Nat.le_induction with
    | base => exact ((tr.valid a).step_of_claim accept).claim_spent
    | succ n _ ih => exact (tr.valid n).spent_next ih
  obtain ⟨c,live,_⟩ := claim_iff.mp ((tr.valid b).step_of_claim again)
  rw [spent b lt] at live
  cases live

theorem exactly_once (live : (tr.state start).slots[k]? = some (some cr)) (fair : tr.FairFor k) :
    ∃! i, start ≤ i ∧ tr.applied i = some (.claim k) := by
  classical
  have existsClaim : ∃ i, start ≤ i ∧ tr.applied i = some (.claim k) := by
    by_contra missing
    have survives : ∀ i, start ≤ i → (tr.state i).slots[k]? = some (some cr) := by
      intro i le
      induction i, le using Nat.le_induction with
      | base => exact live
      | succ i hi ih => exact (tr.valid i).live_next ih (fun found => missing ⟨i,hi,found⟩)
    obtain ⟨i,hi,offer⟩ := fair start (fun n hn => ⟨cr,survives n hn⟩)
    exact missing ⟨i,hi,(tr.valid i).offered_claim offer ⟨cr,survives i hi⟩⟩
  obtain ⟨i,hi,done⟩ := existsClaim
  exact ⟨i,⟨hi,done⟩,fun _ other => tr.claim_unique other.2 done⟩

/-- The unique claim pays exactly the receiver and amount originally recorded,
even if unrelated settlements change balances before the claim is offered. -/
theorem exactly_once_pays (live : (tr.state start).slots[k]? = some (some cr)) (fair : tr.FairFor k) :
    ∃ i, start ≤ i ∧ tr.applied i = some (.claim k) ∧
      tr.state (i+1) = ⟨(tr.state i).funds + Finsupp.single cr.target cr.amount,
        (tr.state i).slots.set k none⟩ ∧
      ∀ j, tr.applied j = some (.claim k) → j = i := by
  obtain ⟨i,⟨hi,done⟩,_⟩ := tr.exactly_once live fair
  have before : ∀ n, start ≤ n → n ≤ i → (tr.state n).slots[k]? = some (some cr) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => live
    | succ j _ ih =>
      intro le
      apply (tr.valid j).live_next (ih (by omega))
      intro earlier
      have same := tr.claim_unique earlier done
      omega
  obtain ⟨paid,old,after⟩ := claim_iff.mp ((tr.valid i).step_of_claim done)
  rw [before i hi (Nat.le_refl _)] at old
  cases old
  exact ⟨i,hi,done,after,fun _ accepted => tr.claim_unique accepted done⟩

def idle (s : Inventory A) : Schedule A :=
  ⟨fun _ => s, fun _ _ => False, fun _ => none, fun _ => none, fun _ => .idle⟩

/-- Starting at any live credit, remaining idle forever witnesses both that
the credit survives and that unconditional eventual delivery fails. -/
theorem can_remain_pending (s : Inventory A) (live : s.slots[k]? = some (some cr)) :
    (∀ i, ((idle s).state i).slots[k]? = some (some cr) ∧ (idle s).applied i = none) ∧
    ¬ (idle s).FairFor k := by
  refine ⟨fun _ => ⟨live,rfl⟩,?_⟩
  intro fair
  obtain ⟨_,_,offered⟩ := fair 0 (fun _ _ => ⟨_,live⟩)
  cases offered

/-- A fair schedule exists for every live claim. Present it on the first
turn and thereafter leave the now-spent slot alone. -/
theorem fair_schedule_exists (s : Inventory A) (live : s.slots[k]? = some (some cr)) :
    ∃ run : Schedule A, run.state 0 = s ∧ run.FairFor k ∧ run.applied 0 = some (.claim k) := by
  let after : Inventory A := ⟨s.funds + Finsupp.single cr.target cr.amount,s.slots.set k none⟩
  let turn : Nat → Option (Op A) | 0 => some (.claim k) | _+1 => none
  let run : Schedule A := {
    state := fun | 0 => s | _+1 => after
    grant := fun _ _ => False
    offered := turn
    applied := turn
    valid := fun | 0 => .committed (.claim live) | _+1 => .idle }
  refine ⟨run,rfl,?_,rfl⟩
  intro since continuous
  cases since with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n =>
    obtain ⟨c,pending⟩ := continuous (n+1) (Nat.le_refl _)
    have spent := (Step.claim (authorized := fun _ => False) live).claim_spent
    change after.slots[k]? = some (some c) at pending
    rw [spent] at pending
    cases pending

end Schedule
end LEE.Settlement.Value
