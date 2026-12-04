import SettlementOutcome
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Native inventory at settlement

Every balance belongs to one public or private holder or to fee custody.
An unredeemed native credit occupies one publication position. Redemption
keeps the position allocated. The boundary operation `collectFee` transfers
custodied funds outside this inventory. A receipt records no additional asset.

Amounts are mathematical naturals. The native program, effective debit grants
and authentic publication lookup are trusted at this interface. A presented,
admissible claim names its durable position. Capacity, proofs, prices, and the
decision to accept a main transaction or a fallback belong to their respective
validation layers.
-/
set_option autoImplicit false
namespace LEE.Settlement.Value

inductive Holding (A : Type) where
  | public (account : A)
  | hidden (account : A)
  | feeInbox
  deriving DecidableEq, Repr

structure Credit (A : Type) where
  source : Holding A
  target : Holding A
  amount : Nat
  deriving DecidableEq, Repr

abbrev Funds (A : Type) := Holding A →₀ Nat

structure Inventory (A : Type) where
  funds : Funds A
  slots : List (Option (Credit A))

inductive Route where
  | promoted
  | deferred
  deriving DecidableEq, Repr

inductive Op (A : Type) where
  | transfer (route : Route) (source target : Holding A) (amount : Nat)
  | claim (id : Nat)
  | collectFee (amount : Nat)
  deriving DecidableEq, Repr

variable {A E : Type}

/-- Splitting `free + single source n` witnesses a debit at that one holder
and leaves every other holding intact. No subtraction can wrap or saturate. -/
inductive Step (authorized : Holding A → Prop) : Inventory A → Op A → Inventory A → Prop where
  | promote {free slots src dst n} : authorized src →
      Step authorized ⟨free + Finsupp.single src n,slots⟩ (.transfer .promoted src dst n)
        ⟨free + Finsupp.single dst n,slots⟩
  | defer {free slots src dst n} : authorized src →
      Step authorized ⟨free + Finsupp.single src n,slots⟩ (.transfer .deferred src dst n)
        ⟨free,slots ++ [some ⟨src,dst,n⟩]⟩
  | claim {s k cr} : s.slots[k]? = some (some cr) →
      Step authorized s (.claim k)
        ⟨s.funds + Finsupp.single cr.target cr.amount,s.slots.set k none⟩
  | collect {free slots n} : Step authorized ⟨free + Finsupp.single .feeInbox n,slots⟩ (.collectFee n)
        ⟨free,slots⟩

/-- Immediate native credits represent a debit and its promoted delivery in
one accepted action. A deferred transfer counts value only in its pending slot. -/
def pending (slots : List (Option (Credit A))) : Nat :=
  (slots.map (fun entry => (entry.map Credit.amount).getD 0)).sum

noncomputable def balances : Funds A →+ Nat := Finsupp.liftAddHom (fun _ => AddMonoidHom.id Nat)

noncomputable def total (s : Inventory A) : Nat := balances s.funds + pending s.slots

def outflow : Op A → Nat
  | .collectFee n => n
  | _ => 0

def exported (ops : List (Op A)) : Nat := (ops.map outflow).sum

@[simp] theorem balance_single (a : Holding A) (n : Nat) : balances (Finsupp.single a n) = n :=
  Finsupp.liftAddHom_apply_single _ _ _

private theorem pending_claim (slots : List (Option (Credit A))) {cr k}
    (live : slots[k]? = some (some cr)) :
    pending slots = cr.amount + pending (slots.set k none) := by
  induction slots generalizing k with
  | nil => simp at live
  | cons x xs ih =>
    cases k with
    | zero => cases live; simp [pending]
    | succ k =>
      have tail := ih (k := k) live
      simp [pending] at tail ⊢
      omega

theorem Step.conserves {grant : Holding A → Prop} {s t op} (move : Step grant s op t) :
    total t + outflow op = total s := by
  cases move with
  | promote => simp [total, outflow, balance_single, Nat.add_assoc]
  | defer => simp [total, outflow, pending, balance_single]; omega
  | claim live => simp [total, outflow, balance_single, pending_claim _ live, Nat.add_assoc]
  | collect => simp [total, outflow, balance_single]; omega

theorem Step.transfer_funded {grant : Holding A → Prop} {s t route src dst n}
    (move : Step grant s (.transfer route src dst n) t) : grant src ∧ n ≤ s.funds src := by
  cases move with
  | promote allowed | defer allowed => exact ⟨allowed,by simp⟩

inductive Run (grant : Holding A → Prop) : Inventory A → List (Op A) → Inventory A → Prop where
  | nil {s} : Run grant s [] s
  | cons {s op u ops t} : Step grant s op u → Run grant u ops t → Run grant s (op :: ops) t

theorem Run.conserves {grant : Holding A → Prop} {s t ops} (run : Run grant s ops t) :
    total t + exported ops = total s := by
  induction run with
  | nil => simp [exported]
  | cons step _ ih =>
    have eq := step.conserves
    simp [exported] at ih ⊢
    omega

/-- Redemption credits exactly the bound target and amount and consumes its position. -/
theorem claim_iff {grant : Holding A → Prop} {s t k} :
    Step grant s (.claim k) t ↔ ∃ cr, s.slots[k]? = some (some cr) ∧
      t = ⟨s.funds + Finsupp.single cr.target cr.amount,s.slots.set k none⟩ := by
  constructor
  · intro move
    cases move with | claim live => exact ⟨_,live,rfl⟩
  · rintro ⟨_,live,rfl⟩
    exact .claim live

theorem claim_enabled_iff {grant : Holding A → Prop} {s k} :
    (∃ t, Step grant s (.claim k) t) ↔ ∃ cr, s.slots[k]? = some (some cr) := by
  constructor
  · rintro ⟨_,move⟩
    obtain ⟨cr,live,_⟩ := claim_iff.mp move
    exact ⟨cr,live⟩
  · rintro ⟨_,live⟩
    exact ⟨_,.claim live⟩

theorem Step.preserve_live {grant : Holding A → Prop} {s t op k cr} (move : Step grant s op t)
    (old : s.slots[k]? = some (some cr)) (other : op ≠ .claim k) : t.slots[k]? = some (some cr) := by
  cases move with
  | promote | collect => exact old
  | defer =>
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
    exact old
  | @claim s i actual live =>
    have diff : k ≠ i := fun eq => other (congrArg Op.claim eq.symm)
    simpa [List.getElem?_set, diff, Ne.symm diff] using old

theorem Step.preserve_spent {grant : Holding A → Prop} {s t op} {k : Nat} (move : Step grant s op t)
    (old : s.slots[k]? = some none) : t.slots[k]? = some none := by
  cases move with
  | promote | collect => exact old
  | defer =>
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
    exact old
  | @claim s i actual live =>
    have diff : k ≠ i := by rintro rfl; rw [old] at live; cases live
    simpa [List.getElem?_set, diff, Ne.symm diff] using old

theorem Step.claim_spent {grant : Holding A → Prop} {s t k} (move : Step grant s (.claim k) t) :
    t.slots[k]? = some none := by
  obtain ⟨cr,live,rfl⟩ := claim_iff.mp move
  simp [List.getElem?_set, (List.getElem?_eq_some_iff.mp live).choose]

/-- Any newly live credit is appended at the next never-before-allocated
position and has an authorized, matching debit. This includes refunds issued
from fee custody. A replayed message body cannot create another live credit. -/
theorem Step.new_credit {grant : Holding A → Prop} {s t op k cr} (move : Step grant s op t)
    (absent : s.slots[k]? ≠ some (some cr)) (present : t.slots[k]? = some (some cr)) :
    op = .transfer .deferred cr.source cr.target cr.amount ∧ k = s.slots.length ∧
      grant cr.source ∧ s.funds = t.funds + Finsupp.single cr.source cr.amount := by
  cases move with
  | promote | collect => exact False.elim (absent present)
  | @claim s i actual live =>
    by_cases eq : k = i
    · subst k
      simp [List.getElem?_set,(List.getElem?_eq_some_iff.mp live).choose] at present
    · exact False.elim (absent (by simpa [List.getElem?_set,eq,Ne.symm eq] using present))
  | @defer free slots src dst n auth =>
    change (slots ++ [some ⟨src,dst,n⟩])[k]? = some (some cr) at present
    by_cases lt : k < slots.length
    · exact False.elim (absent (by simpa [List.getElem?_append_left lt] using present))
    · have bound := (List.getElem?_eq_some_iff.mp present).choose
      simp at bound
      obtain rfl : k = slots.length := by omega
      simp at present
      cases present
      exact ⟨rfl,rfl,auth,rfl⟩

/-- Following an output credit back through an arbitrary execution exposes
the issuing native step and its actual predecessor. Starting with no pending
slots discharges the initial absence condition for all positions. -/
theorem Run.trace_credit {grant : Holding A → Prop} {s t ops k cr} (run : Run grant s ops t)
    (absent : s.slots[k]? ≠ some (some cr)) (live : t.slots[k]? = some (some cr)) :
    ∃ before after first rest,
      ops = first ++ .transfer .deferred cr.source cr.target cr.amount :: rest ∧
      Run grant s first before ∧ Step grant before (.transfer .deferred cr.source cr.target cr.amount) after ∧
      Run grant after rest t ∧ k = before.slots.length ∧ grant cr.source ∧
      before.funds = after.funds + Finsupp.single cr.source cr.amount := by
  induction run with
  | nil => exact False.elim (absent live)
  | @cons s op u ops t move tail ih =>
    by_cases here : u.slots[k]? = some (some cr)
    · obtain ⟨rfl,index,auth,debit⟩ := move.new_credit absent here
      exact ⟨s,u,[],ops,rfl,.nil,move,tail,index,auth,debit⟩
    · obtain ⟨before,after,first,rest,rfl,prior,issued,later,binding⟩ := ih here live
      exact ⟨before,after,op :: first,rest,rfl,.cons move prior,issued,later,binding⟩

theorem Run.no_claim_of_spent {grant : Holding A → Prop} {s t ops k} (run : Run grant s ops t)
    (old : s.slots[k]? = some none) : .claim k ∉ ops := by
  induction run with
  | nil => simp
  | cons move _ ih =>
    intro mem
    rcases List.mem_cons.mp mem with eq | later
    · subst_vars
      obtain ⟨_,live,_⟩ := claim_iff.mp move
      rw [old] at live
      cases live
    · exact ih (move.preserve_spent old) later

theorem Run.claims_once {grant : Holding A → Prop} {s t ops} (run : Run grant s ops t) :
    (ops.filterMap (fun | .claim k => some k | _ => none)).Nodup := by
  induction run with
  | nil => simp
  | @cons s op mid ops t move tail ih =>
    cases op with
    | transfer | collectFee => exact ih
    | claim k =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih⟩
      rintro member
      obtain ⟨e,mem,matchId⟩ := List.mem_filterMap.mp member
      cases e <;> cases matchId
      exact tail.no_claim_of_spent move.claim_spent mem

/-- Selection is external. The charged fallback executes its own authorized
operations from the common predecessor, independently of any staged main effects. -/
inductive Settles (grant : Holding A → Prop) (pre : Inventory A) :
    Outcome E (List (Op A)) → Inventory A → Prop where
  | main {ops post} : Run grant pre ops post → Settles grant pre (.main ops) post
  | reverted {err feeOps post} : Run grant pre feeOps post → Settles grant pre (.reverted err feeOps) post
  | rejected {err} : Settles grant pre (.rejected err) pre

theorem Settles.conserves {grant : Holding A → Prop} {pre post : Inventory A} {decision : Outcome E (List (Op A))}
    (settlement : Settles grant pre decision post) :
    total post + ((decision.value?).map exported).getD 0 = total pre := by
  cases settlement with
  | main run | reverted run => exact run.conserves
  | rejected => exact Nat.add_zero _

/-- A history records the selected effect for each separate settlement.
Rejected entries contribute no outflow or claimed occurrence. -/
inductive History (grant : Holding A → Prop) :
    Inventory A → List (Outcome E (List (Op A))) → Inventory A → Prop where
  | nil {s} : History grant s [] s
  | cons {s decision u rest t} : Settles grant s decision u → History grant u rest t →
      History grant s (decision :: rest) t

theorem History.conserves {grant : Holding A → Prop} {s t : Inventory A} {decisions : List (Outcome E (List (Op A)))}
    (history : History grant s decisions t) :
    total t + (decisions.map (fun result => (result.value?.map exported).getD 0)).sum = total s := by
  induction history with
  | nil => simp
  | cons selected _ ih =>
    have eq := selected.conserves
    simp only [List.map_cons,List.sum_cons]
    omega

end LEE.Settlement.Value
