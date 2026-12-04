import ResourceLedgerApplication
import PublicLedgerSelection

/-! Recover the full observed ledger by combining two independent facts about
each selected branch: the actor or native credit determines its public cells,
and the selected journal determines its chain resources. -/
set_option autoImplicit false
namespace LEE.V041.ResourceLedgerBridge
open Component
open ReplaySettlement (Guest Preparation Envelope Entry)
open SettlementAtomicity (Fault)
open WorkStack (Actor Side)

private abbrev Raw := Except Tagged.Error Side
private def logOf : Raw → List Entry
  | .ok pub => pub.inputs
  | .error _ => []

def render (answer : PublicLedgerBridge.Receipt × State) : PreparedLedger.Receipt × State :=
  (answer.1.outcome,answer.2)

private def withResources (root : List SpendBinding.Commitment → Nat) (program : Actor → Nat)
    (g : Guest) (p : Preparation) (env : Envelope) (s : State) (raw : Raw) :
    PreparedLedger.Receipt × (Nat → Nat) → PreparedLedger.Receipt × State
  | (.main xs,cells) => (.main xs,ResourceLedger.commit root s cells (mainJournal program g p env (logOf raw)))
  | (.reverted e xs,cells) => (.reverted e xs,ResourceLedger.commit root s cells (feeJournal env))
  | (.rejected e,_) => (.rejected e,s)

private theorem from_release {root program g p env s limit raw out}
    (completed : ReplaySettlement.finish program g root s s limit
      (ReplaySettlement.transaction program g p env) raw = out) :
    withResources root program g p env (view s) raw (PublicLedgerBridge.project s out) =
      ((PreparedLedger.record s out).1,view (PreparedLedger.record s out).2) := by
  have state := view_record_finish completed
  cases out <;> exact Prod.ext rfl state.symm

private theorem from_ideal {root program g p env s limit raw}
    {choice : PublicLedger.Receipt Nat Fault Entry} {cells : Nat → Nat}
    (allowed : PublicLedger.Effect Fault.charged PublicLedgerBridge.target id (view s).data
      (PublicLedgerBridge.controls program g s limit p env)
      (Part.some (PublicLedgerBridge.trialRaw (IdealReplay.tagResult raw))) (choice,cells)) :
    render (ResourceLedger.advance root (PublicLedgerBridge.events program g) (mainJournal program g p env)
      (feeJournal env) (view s) (choice,cells)) =
    withResources root program g p env (view s) raw
      (PublicLedgerBridge.observe (PublicLedger.mapReceipt (PublicLedgerBridge.events program g) choice,cells)) := by
  cases choice with
  | rejected | proofFee => rfl
  | main log =>
    obtain ⟨used,final,observed,_,_,logged,_⟩ := allowed
    have source : logOf raw = used := by
      cases raw <;> cases Part.mem_some_iff.mp observed
      rfl
    change log = used at logged
    rw [← logged] at source
    simp only [render,ResourceLedger.advance,PublicLedgerBridge.observe,PublicLedger.mapReceipt,
      PublicLedger.Receipt.outcome,withResources,source]
  | externalFee =>
    obtain ⟨_,funding,_,survivor⟩ := allowed
    have absent : env.fallback = none := by
      cases offer : env.fallback <;> simp_all [PublicLedgerBridge.controls]
    change cells = (view s).data at survivor
    simp only [render,ResourceLedger.advance,PublicLedgerBridge.observe,PublicLedger.mapReceipt,
      PublicLedger.Receipt.outcome,withResources,feeJournal,absent,survivor]

/-- A finite tagged result at an admitted head. The ideal uses its own public
endpoint log to build the main journal and starts each fallback at the old head. -/
theorem finish_agrees (root program g p env s limit raw) (admitted : env.admission = none) :
    let ctl := PublicLedgerBridge.controls program g s limit p env
    let result := PublicLedgerBridge.trialRaw (IdealReplay.tagResult raw)
    let picked := PublicLedger.finish Fault.charged PublicLedgerBridge.target id (view s).data ctl result
    let actual := ReplaySettlement.finish program g root s s limit (ReplaySettlement.transaction program g p env) raw
    render (ResourceLedger.advance root (PublicLedgerBridge.events program g) (mainJournal program g p env)
      (feeJournal env) (view s) picked) = ((PreparedLedger.record s actual).1,view (PreparedLedger.record s actual).2) := by
  intro ctl result picked actual
  have used : picked ∈ PublicLedger.step Fault.charged PublicLedgerBridge.target id (view s).data ctl
      (Part.some result) := by
    rw [PublicLedger.admitted _ _ _ _ _ _ (show ctl.admission = none from admitted),Part.map_some]
    exact Part.mem_some _
  have allowed := PublicLedger.permitted _ _ _ _ _ _ _ used
  have common := PublicLedgerBridge.finish_eq program g root s limit p env raw
  rw [PublicLedger.finish_events] at common
  calc
    _ = withResources root program g p env (view s) raw
        (PublicLedgerBridge.observe (PublicLedger.mapReceipt (PublicLedgerBridge.events program g) picked.1,picked.2)) :=
      from_ideal (limit := limit) allowed
    _ = withResources root program g p env (view s) raw (PublicLedgerBridge.project s actual) :=
      congrArg _ common.symm
    _ = _ := from_release (p := p) (limit := limit) rfl

end LEE.V041.ResourceLedgerBridge
