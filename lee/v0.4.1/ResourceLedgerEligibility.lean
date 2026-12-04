import ResourceLedgerInputs
import PreparedReplayCharge

/-! Valid private preparation excludes malformed public offers. Every actual
failure considered for funding is then a guest replay error or an unsupported
clear publication. Admission and application refusals keep their own branches. -/
set_option autoImplicit false
namespace LEE.V041.ResourceLedgerBridge
open Component (PublicLedger.Controls)
open SettlementAtomicity (Fault)
open ReplaySettlement (Entry Guest Preparation Envelope)
open PublicLedgerBridge (controls encoding explain target trialRaw)

private theorem support_charged {program g s limit p env log e}
    (refused : (controls program g s limit p env).support log = some e) : e.charged = true := by
  change (SettlementAtomicity.unboundAddress s env.bindings
      (PublicLedgerBridge.publications program g p log)).map Fault.unbound = some e at refused
  obtain ⟨dst,_,rfl⟩ := Option.map_eq_some_iff.mp refused
  rfl

private theorem finish_reached {g : Guest} {p : Preparation} (fixed : p.Valid g)
    (program : WorkStack.Actor → Nat) (s : SettlementAtomicity.Ledger) (limit : Nat) (env : Envelope)
    {raw} (reach : raw ∈ Tagged.publicRun (ReplaySettlement.erase g) ⟨(view s).data,[]⟩ p.word) :
    Component.PublicLedger.finish (fun _ : Fault => true) target id (view s).data (controls program g s limit p env)
      (trialRaw (IdealReplay.tagResult raw)) =
    Component.PublicLedger.finish Fault.charged target id (view s).data (controls program g s limit p env)
      (trialRaw (IdealReplay.tagResult raw)) := by
  cases raw with
  | error e =>
    have charged := ReplaySettlement.prepared_replay_charged fixed reach
    simp only [IdealReplay.tagResult,trialRaw,Component.PublicLedger.finish,Component.PublicLedger.onFailure,charged]
  | ok pub =>
    cases check : (controls program g s limit p env).support pub.inputs with
    | none => simp only [IdealReplay.tagResult,trialRaw,Component.PublicLedger.finish,check]
    | some e =>
      have charged := support_charged check
      simp only [IdealReplay.tagResult,trialRaw,Component.PublicLedger.finish,check,
        Component.PublicLedger.onFailure,charged]

/-- At every live head and for every valid preparation the independent ledger
may treat every failure reaching its funding branch as eligible. Equality in
`Part` includes admitted divergence and rejection before the endpoint starts. -/
theorem run_all_eligible {g : Guest} {p : Preparation} (fixed : p.Valid g)
    (program : WorkStack.Actor → Nat) (s : SettlementAtomicity.Ledger) (limit : Nat) (env : Envelope) :
    Component.PublicLedger.step (fun _ : Fault => true) target id (view s).data (controls program g s limit p env)
      (Component.PublicLedger.endpoint FlatRefinement.side
        (fun a => FlatRefinement.program (ReplaySettlement.erase g) a.val)
        encoding.addresses explain encoding.entry (view s).data (FlatRefinement.ports p.word)) =
    Component.PublicLedger.step Fault.charged target id (view s).data (controls program g s limit p env)
      (Component.PublicLedger.endpoint FlatRefinement.side
        (fun a => FlatRefinement.program (ReplaySettlement.erase g) a.val)
        encoding.addresses explain encoding.entry (view s).data (FlatRefinement.ports p.word)) := by
  cases gate : (controls program g s limit p env).admission with
  | some e => simp only [Component.PublicLedger.step,gate]
  | none =>
    simp only [Component.PublicLedger.step,gate,PublicLedgerBridge.endpoint_eq fixed,Part.map_map]
    apply Part.ext
    intro answer
    simp only [Part.mem_map_iff,Function.comp_apply]
    constructor <;> rintro ⟨raw,reach,rfl⟩
    · exact ⟨raw,reach,(finish_reached fixed program s limit env reach).symm⟩
    · exact ⟨raw,reach,finish_reached fixed program s limit env reach⟩

end LEE.V041.ResourceLedgerBridge
