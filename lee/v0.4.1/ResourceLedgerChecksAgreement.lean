import ResourceLedgerInputs
import ComponentResourceChecks
import PublicLedgerHistory
import Batteries.Tactic.OpenPrivate

/-! Agreement of the independently ordered resource checks at the common ledger
head. Only configurable admission can consult information outside the view. -/
set_option autoImplicit false
namespace LEE.V041.ResourceLedgerBridge
open SettlementAtomicity (Fault Diff Ledger Publication)
open ReplaySettlement (Preparation Envelope)
namespace Checks
export LEE.Component.ResourceLedger.Checks (Errors unbound support spendFault bindingFault preflight freshNote)
end Checks

abbrev Admission := State → Preparation → Envelope → Option Fault

def errors : Checks.Errors Nat Nat Nat Fault :=
  ⟨.spentNullifier,.unknownRoot,.duplicateNullifiers,.usedBinding,.unbound,.unboundAtApply⟩

/-- Only clear publications require recovery support at their receiver. -/
def requiredAddress (p : Publication) : Option Nat :=
  if p.randomness.isNone then some p.body.to.1 else none

theorem unbound_eq (s : Ledger) (bs : List SettlementAtomicity.Binding) (ps : List Publication) :
    Checks.unbound (view s).bindings bs (ps.map requiredAddress) = SettlementAtomicity.unboundAddress s bs ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases rand : p.randomness with
    | some value =>
      simpa [requiredAddress,rand,Checks.unbound,SettlementAtomicity.unboundAddress,List.find?_cons] using ih
    | none =>
      by_cases fresh : (bs.lookup p.body.to.1).isNone && (s.bindings p.body.to.1).isNone
      · simp [requiredAddress,rand,Checks.unbound,SettlementAtomicity.unboundAddress,List.find?_cons,view,fresh]
      · simpa [requiredAddress,rand,Checks.unbound,SettlementAtomicity.unboundAddress,List.find?_cons,view,fresh]
          using ih

theorem support_eq (s : Ledger) (bs : List SettlementAtomicity.Binding) (ps : List Publication) :
    Checks.support errors (view s) bs (ps.map requiredAddress) = SettlementAtomicity.unsupported s bs ps :=
  congrArg (Option.map Fault.unbound) (unbound_eq s bs ps)

open private spendFault bindingFault in SettlementAtomicity.preflight in
private theorem scans (s : Ledger) :
    (∀ rows, Checks.spendFault errors (view s).spent (view s).roots rows = spendFault s rows) ∧
    (∀ seen rows, Checks.bindingFault errors (view s).bindings seen rows = bindingFault s seen rows) := by
  constructor
  · intro rows
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨nf,root⟩ := row
      simp only [Checks.spendFault,spendFault,ih]
      rfl
  · intro seen rows
    induction rows generalizing seen with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨addr,key⟩ := row
      simp only [Checks.bindingFault,bindingFault,ih]
      rfl

/-- All release diffs have the same first apply refusal in the ideal scanner:
spend rows and their historical roots, duplicate nullifiers, recovery bindings,
then unsupported clear publications. Other candidate fields never enter this check. -/
theorem preflight_eq (s : Ledger) (d : Diff) :
    Checks.preflight errors (view s) d.spends d.bindings (d.published.map requiredAddress) =
      SettlementAtomicity.preflight s d := by
  unfold Checks.preflight SettlementAtomicity.preflight
  rw [unbound_eq,(scans s).1,(scans s).2]
  rfl

/-- The default policy treats admission as proof material on the incoming envelope. -/
def envelopeAdmission : Admission := fun _ _ env => env.admission

/-- The live policy of the funded account slice: reject a previously registered
successor note first, then inspect the journal's spend rows on this head. -/
def journalAdmission : Admission := fun s _ env =>
  if env.notes.any (fun note => decide (note ∈ s.registered)) then some .staleCommitment
  else Checks.preflight errors s env.spends [] []

theorem journalAdmission_eq (s : Ledger) (p : Preparation) (env : Envelope) :
    journalAdmission (view s) p env =
      (if env.notes.any (fun note => decide (note ∈ s.registered)) then some .staleCommitment
       else SettlementAtomicity.preflight s {notes := env.notes,spends := env.spends}) := by
  change (if env.notes.any (fun note => decide (note ∈ s.registered)) then _ else _) = _
  split <;> first | rfl | exact preflight_eq s {notes := env.notes,spends := env.spends}


def guardSet (c : PreparedLedger.Context) (admit : Admission) (s : State)
    (a : PreparedLedger.Attempt c.guest) : PublicLedgerBridge.Controls :=
  let env := a.envelope
  let needs := fun log =>
    (PublicLedgerBridge.publications c.program c.guest a.preparation log).map requiredAddress
  {admission := admit s a.preparation env
   feeFresh := env.fallback.bind fun fb => Checks.freshNote s fb.commitment .staleCommitment
   support := fun log => Checks.support errors s env.bindings (needs log)
   mainCheck := fun log => Checks.preflight errors s env.spends env.bindings (needs log)
   feeCheck := env.fallback.bind fun fb =>
     Checks.preflight errors s [fb.spend] (env.bindings.filter (fun b => b.1 == fb.crossing.presentedSender)) []
   externalCheck := none
   funding := match env.fallback with
     | some fb => .proof fb.crossing.recipient fb.crossing.amount
     | none => if env.externalFee then .external else .absent
   limit := c.feeLimit, overflow := .creditOverflow}

theorem guardSet_eq {c : PreparedLedger.Context} {admit : Admission} {s : Ledger}
    {a : PreparedLedger.Attempt c.guest}
    (agreement : admit (view s) a.preparation a.envelope = c.admission s a.preparation a.envelope) :
    guardSet c admit (view s) a = PublicLedgerBridge.guards c s a := by
  unfold guardSet PublicLedgerBridge.guards PublicLedgerBridge.controls PreparedLedger.envelopeAt
  dsimp only
  rw [agreement]
  congr 1
  · funext log; exact support_eq .. 
  · funext log
    exact preflight_eq s {
      spends := a.envelope.spends, bindings := a.envelope.bindings
      published := PublicLedgerBridge.publications c.program c.guest a.preparation log}
  · congr 1
    funext fb
    exact preflight_eq s {
      spends := [fb.spend], bindings := SettlementAtomicity.payerBindings a.envelope.bindings fb.crossing}

end LEE.V041.ResourceLedgerBridge
