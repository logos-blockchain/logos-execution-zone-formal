import ResourceLedgerInputs
import PreparedLedger

/-! Application of a completed tagged replay to the observable chain resources.
The candidate journals are computed from the original envelope and delivered inputs.
The release receipt selects a journal only after application preflight succeeds. -/
set_option autoImplicit false
namespace LEE.V041.ResourceLedgerBridge
open SettlementAtomicity
open ReplaySettlement (Guest Preparation Envelope transaction stage trialResult finish)
open WorkStack (Actor Side)
open SpendBinding (Commitment)

def advanceRecord (root : List Commitment → Nat) (program : Actor → Nat) (g : Guest)
    (p : Preparation) (env : Envelope) (live : Ledger) (raw : Except Tagged.Error Side) :
    PreparedLedger.Result → State
  | .rejected _ => view live
  | .main (final,_) =>
      let log := match raw with | .ok pub => pub.inputs | .error _ => []
      Component.ResourceLedger.commit root (view live) (view final).data (mainJournal program g p env log)
  | .reverted _ (final,_) =>
      Component.ResourceLedger.commit root (view live) (view final).data (feeJournal env)

private def resources (d : Diff) : Journal :=
  ⟨d.notes,d.published.map Publication.commitment,d.spends.map Prod.fst,d.bindings⟩

private theorem commit_applied {root live d final events}
    (applied : Applied root live d final events) :
    view final = Component.ResourceLedger.commit root (view live) (view final).data (resources d) := by
  unfold view Component.ResourceLedger.commit
  congr 1
  · exact applied.leaves
  · exact applied.registered
  · exact applied.roots
  · exact applied.spent
  · exact funext applied.bindings

private theorem fallback_shape {pre limit tx fb st}
    (ok : fallbackTrial pre (nativeCredit limit) tx fb = .ok st) :
    st.extraNotes = [] ∧ st.published = [] := by
  by_cases stale : fb.commitment ∈ pre.registered
  · simp [fallbackTrial,stale] at ok
  by_cases fits : (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit
  · unfold nativeRecipient at fits
    simp [fallbackTrial,stale,trial,nativeCredit,execute,fits,unsupported,unboundAddress] at ok
    subst st
    exact ⟨rfl,rfl⟩
  · unfold nativeRecipient at fits
    simp [fallbackTrial,stale,trial,nativeCredit,execute,fits] at ok

private theorem successful_stage {program g pre tx raw st}
    (success : trialResult program g pre tx raw = .ok st) :
    ∃ pub, raw = .ok pub ∧ st = stage program g pre pub := by
  cases raw with
  | error e => cases success
  | ok pub =>
    cases checked : ReplaySettlement.postcheck pre tx (stage program g pre pub) with
    | some e => simp [trialResult,checked] at success
    | none => exact ⟨pub,rfl,by simpa [trialResult,checked] using success.symm⟩

/-- Validation and application may use different heads. A failed preflight preserves the
entire application head, including its current set of registered roots. -/
theorem view_record_finish {root program g p env pre live feeLimit raw out}
    (finished : finish program g root pre live feeLimit (transaction program g p env) raw = out) :
    view (PreparedLedger.record live out).2 = advanceRecord root program g p env live raw out := by
  let tx := transaction program g p {env with admission := none}
  let result := trialResult program g pre tx raw
  let chosen := selectResult pre (nativeCredit feeLimit) tx result
  have sel : SelectionFor pre (nativeCredit feeLimit) tx result chosen := selectResult_iff.mp rfl
  have app : Application root live chosen out := application_iff.mp finished
  generalize chosen = choice at sel app
  cases sel with
  | admission _ | structural _ _ _ | unfunded _ _ _ _ _ | failedFallback _ _ _ _ _ =>
    cases app; rfl
  | main adm done =>
    obtain ⟨pub,rfl,rfl⟩ := successful_stage done
    cases app with
    | mainRejected _ => rfl
    | main applied =>
      simpa only [PreparedLedger.record,advanceRecord,resources,stage,tx,transaction,mainJournal,
        PublicLedgerBridge.publications,List.append_nil] using commit_applied applied
  | external _ _ _ absent _ =>
    cases app with
    | revertRejected _ => rfl
    | reverted applied =>
      change env.fallback = none at absent
      simpa only [advanceRecord,PreparedLedger.record,feeJournal,absent] using commit_applied applied
  | fallback _ _ _ offered accepted =>
    obtain ⟨notes,pubs⟩ := fallback_shape accepted
    change env.fallback = some _ at offered
    cases app with
    | revertRejected _ => rfl
    | reverted applied =>
      simpa only [advanceRecord,PreparedLedger.record,feeJournal,offered,resources,notes,pubs,
        List.map_nil,List.map_cons] using commit_applied applied

end LEE.V041.ResourceLedgerBridge
