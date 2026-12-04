import ComponentCoalgebra
import ResourceLedgerEffects
import ResourceLedgerChecksAgreement
import ResourceLedgerEligibility

/-! Fixed-input refinement of same-head settlement through arbitrary finite
histories of valid private-root preparations. The ideal runs its public
endpoint and computes the spends, roots, bindings and publication checks
from its own evolving ledger. Only the configurable admission predicate is
a parameter of this comparison. -/
set_option autoImplicit false
namespace LEE.V041.ResourceLedgerBridge
open LEE.Component
open PreparedLedger (Context Attempt envelopeAt release)
open SettlementAtomicity (Fault)

def ideal (c : Context) (admit : Admission) :
    Open (Attempt c.guest) PreparedLedger.Receipt Empty State := fun s a =>
  (ResourceLedger.wireMachine c.root FlatRefinement.side
    (fun actor => FlatRefinement.program (ReplaySettlement.erase c.guest) actor.val)
    PublicLedgerBridge.encoding PublicLedgerBridge.explain (fun _ => true) (PublicLedgerBridge.events c.program c.guest)
    (fun i => FlatRefinement.ports i.preparation.word) (guardSet c admit)
    (fun i => mainJournal c.program c.guest i.preparation i.envelope) (fun i => feeJournal i.envelope) s a).map
      (Except.map render)

def SameAdmission (c : Context) (admit : Admission) : Prop :=
  ∀ s (a : Attempt c.guest), admit (view s) a.preparation a.envelope = c.admission s a.preparation a.envelope

/-- The state map forgets signers' nonces and keys, account existence at zero,
and the separate index of publication bodies. Both sides see the identical
prepared attempt. Normal settlement checks receive no release-side answers. -/
theorem ledger_commutes (c : Context) (admit : Admission) (same : SameAdmission c admit) :
    Commutes view (release c) (ideal c admit) := by
  intro s a
  simp only [ideal,ResourceLedger.wireMachine,ResourceLedger.step,release,Part.map_map]
  rw [guardSet_eq (same s a)]
  let env := envelopeAt c s a
  rw [show PublicLedgerBridge.encoding.target = PublicLedgerBridge.target from rfl,
    show PublicLedgerBridge.guards c s a =
      PublicLedgerBridge.controls c.program c.guest s c.feeLimit a.preparation env from rfl,
    run_all_eligible a.valid c.program s c.feeLimit env]
  let ctl := PublicLedgerBridge.controls c.program c.guest s c.feeLimit a.preparation env
  cases gate : env.admission with
  | some e =>
    rw [PublicLedger.denied _ _ _ _ _ _ (show ctl.admission = some e from gate),
      ReplaySettlement.admission_first gate]
    rfl
  | none =>
    rw [PublicLedger.admitted _ _ _ _ _ _ (show ctl.admission = none from gate),
      PublicLedgerBridge.endpoint_eq a.valid]
    simp only [ReplaySettlement.settle,show (envelopeAt c s a).admission = none from gate,Part.map_map]
    congr 1
    funext raw
    exact congrArg (Except.ok (ε := Empty))
      (finish_agrees c.root c.program c.guest a.preparation env s c.feeLimit raw gate)

/-- The ordinary Mathlib coalgebra homomorphism with this state projection. -/
def ledger_hom (c : Context) (admit : Admission) (same : SameAdmission c admit) :
    PartialCoalgebra.Hom (release c) (ideal c admit) :=
  PartialCoalgebra.homOfCommutes view (ledger_commutes c admit same)

theorem history_agreement (c : Context) (admit : Admission) (same : SameAdmission c admit)
    (s : SettlementAtomicity.Ledger) (attempts : List (Attempt c.guest)) :
    history (ideal c admit) (view s) attempts =
      (history (release c) s attempts).map (mapState view) :=
  (ledger_commutes c admit same).history s attempts

def withAdmission (c : Context) (admit : Admission) : Context :=
  {c with admission := fun s p env => admit (view s) p env}

/-- Any admission policy expressed over these resources gives an unconditional
finite-history equivalence. No termination, successful replay, supplied gate
answers or intermediate ledgers occur in the statement. -/
theorem configured_history (c : Context) (admit : Admission) (s : SettlementAtomicity.Ledger)
    (attempts : List (Attempt c.guest)) :
    history (ideal c admit) (view s) attempts =
      (history (release (withAdmission c admit)) s attempts).map (mapState view) :=
  history_agreement (withAdmission c admit) admit (fun _ _ => rfl) s attempts

end LEE.V041.ResourceLedgerBridge
