import PublicLedgerControls

/-! All selected and applied branches on one head. The prepared envelope fixes
the proof fee's recipient and amount. Its checks never supply the credit. -/
set_option autoImplicit false
namespace LEE.V041.PublicLedgerBridge
open SettlementAtomicity
open ReplaySettlement (Entry Guest Preparation Envelope transaction)
open PreparedLedger (record)
open WorkStack (Actor Side)

def project (head : Ledger) (r : PreparedLedger.Result) : PreparedLedger.Receipt × (Nat → Nat) :=
  ((record head r).1,view (record head r).2)

def observe (answer : Receipt × (Nat → Nat)) : PreparedLedger.Receipt × (Nat → Nat) :=
  (answer.1.outcome,answer.2)

private theorem project_main (root head d cells)
    (writes : ∀ f xs, Applied root head d f xs → view f = cells) :
    project head (applySelected root head (.main d)) =
      match preflight head d with
      | some e => (.rejected e,view head)
      | none => (.main d.events,cells) := by
  cases h : applyDiff root head d with
  | error e => rw [apply_error_iff.mp h]; simp [applySelected,h,project,record]
  | ok pair =>
    obtain ⟨f,xs⟩ := pair
    have applied := apply_ok_iff.mp h
    rw [applied.checked]
    exact (by simp [applySelected,h,project,record,applied.events,writes _ _ applied])

private theorem project_revert (root head d cells cause)
    (writes : ∀ f xs, Applied root head d f xs → view f = cells) :
    project head (applySelected root head (.reverted cause d)) =
      match preflight head d with
      | some e => (.rejected e,view head)
      | none => (.reverted cause d.events,cells) := by
  cases h : applyDiff root head d with
  | error e => rw [apply_error_iff.mp h]; simp [applySelected,h,project,record]
  | ok pair =>
    obtain ⟨f,xs⟩ := pair
    have applied := apply_ok_iff.mp h
    rw [applied.checked]
    simp [applySelected,h,project,record,applied.events,writes _ _ applied]

private theorem failed (program g root head limit p env cause) :
    let tx := transaction program g p env
    project head (applySelected root head (selectTrial head (nativeCredit limit) tx (.error cause))) =
      observe (Ideal.onFailure Fault.charged (view head) (controls program g head limit p env) cause) := by
  dsimp only
  let tx := transaction program g p env
  by_cases charge : cause.charged = true
  · cases fee : env.fallback with
    | none =>
      have noFee : tx.fallback = none := fee
      cases external : env.externalFee with
      | false =>
        change project head (applySelected root head (selectTrial head (nativeCredit limit) tx _)) = _
        have refused : selectTrial head (nativeCredit limit) tx (.error cause) = .rejected cause := by
          change (if !cause.charged then (Settlement.Outcome.rejected cause : Settlement.Outcome Fault Diff) else _) = _
          simp only [charge,Bool.not_true,Bool.false_eq_true,if_false]
          rw [noFee]
          simp [show tx.externalFee = false from external]
        rw [refused]
        simp [charge,external,fee,
          Ideal.onFailure,controls,observe,project,record,applySelected,Component.PublicLedger.Receipt.outcome]
      | true =>
        rw [selectTrial_external charge (show tx.externalFee = true from external) noFee,
          project_revert _ _ _ (view head) _ (fun _ _ app => external_data app)]
        simp [Ideal.onFailure,controls,charge,fee,external,observe,Component.PublicLedger.Receipt.outcome]
        rfl
    | some fb =>
      have proof : tx.fallback = some fb := fee
      by_cases stale : fb.commitment ∈ head.registered
      · have refused : fallbackTrial head (nativeCredit limit) tx fb = .error .staleCommitment := by
          simp [fallbackTrial,stale]
        rw [selectTrial_failed_fallback charge proof refused]
        simp [Ideal.onFailure,controls,charge,fee,stale,observe,project,record,applySelected,
          Component.PublicLedger.Receipt.outcome]
      · by_cases fits : view head fb.crossing.recipient + fb.crossing.amount ≤ limit
        · let st : Stage := {writes := [(fb.crossing.recipient,creditedAccount head fb.crossing)]}
          have bound : (nativeRecipient head fb.crossing).data + fb.crossing.amount ≤ limit := fits
          have trial : fallbackTrial head (nativeCredit limit) tx fb = .ok st := by
            simp only [fallbackTrial,if_neg stale]
            unfold SettlementAtomicity.trial nativeCredit nativeRecipient at *
            simp [execute,st,creditedAccount,nativeRecipient,bound]
            rfl
          rw [selectTrial_fallback charge proof trial]
          change project head (applySelected root head (.reverted cause (ReplaySettlement.feeDiff head env fb))) = _
          rw [project_revert _ _ _ (Ideal.credit (view head) fb.crossing.recipient fb.crossing.amount) _
            (fun _ _ app => fee_data app)]
          simp only [Ideal.onFailure,charge,controls,fee,Option.some_bind,if_neg stale,fits,if_true,
            Bool.not_true,Bool.false_eq_true,if_false]
          cases guard : preflight head (ReplaySettlement.feeDiff head env fb) with
          | none | some =>
            rw [show preflight head {spends := [fb.spend],bindings := payerBindings env.bindings fb.crossing} = _ from guard]
            rfl
        · have overflow : ¬ (nativeRecipient head fb.crossing).data + fb.crossing.amount ≤ limit := fits
          have refused : fallbackTrial head (nativeCredit limit) tx fb = .error .creditOverflow := by
            unfold nativeRecipient at overflow
            simp [fallbackTrial,stale,trial,nativeCredit,execute,overflow]
          rw [selectTrial_failed_fallback charge proof refused]
          simp [Ideal.onFailure,controls,charge,fee,stale,fits,observe,project,record,applySelected,
            Component.PublicLedger.Receipt.outcome]
  · have structural : cause.charged = false := Bool.eq_false_iff.mpr charge
    have refused : selectTrial head (nativeCredit limit) tx (.error cause) = .rejected cause := by
      change (if !cause.charged then (Settlement.Outcome.rejected cause : Settlement.Outcome Fault Diff) else _) = _
      rw [structural]; rfl
    rw [refused]
    simp [structural,Ideal.onFailure,observe,project,record,
      applySelected,Component.PublicLedger.Receipt.outcome]

theorem finish_eq (program g root head limit p env raw) :
    project head (ReplaySettlement.finish program g root head head limit (transaction program g p env) raw) =
      observe (Ideal.finish Fault.charged target (events program g) (view head) (controls program g head limit p env)
        (trialRaw (IdealReplay.tagResult raw))) := by
  let tx := transaction program g p env
  cases raw with
  | error e => exact failed program g root head limit p env _
  | ok pub =>
    let st := ReplaySettlement.stage program g head pub
    cases post : ReplaySettlement.postcheck head tx st with
    | some e =>
      change project head (applySelected _ _ (selectTrial _ _ tx (ReplaySettlement.trialResult _ _ _ tx (.ok pub)))) = _
      rw [show ReplaySettlement.trialResult program g head tx (.ok pub) = .error e by
        simp only [ReplaySettlement.trialResult,show ReplaySettlement.postcheck head tx (ReplaySettlement.stage program g head pub) = some e from post]]
      simp only [trialRaw,IdealReplay.tagResult,Ideal.finish]
      rw [show (controls program g head limit p env).support pub.inputs = some e from post]
      exact failed .. 
    | none =>
      change project head (applySelected _ _ (selectTrial _ _ tx (ReplaySettlement.trialResult _ _ _ tx (.ok pub)))) = _
      rw [show ReplaySettlement.trialResult program g head tx (.ok pub) = .ok st by
        simp only [ReplaySettlement.trialResult,show ReplaySettlement.postcheck head tx (ReplaySettlement.stage program g head pub) = none from post,st]]
      change project head (applySelected _ _ (.main (mainDiff head tx st))) = _
      rw [project_main _ _ _ (Ideal.mainCells target (view head) pub.state pub.inputs)
        (fun _ _ app => main_data app)]
      simp only [trialRaw,IdealReplay.tagResult,Ideal.finish]
      rw [show (controls program g head limit p env).support pub.inputs = none from post]
      cases h : preflight head (mainDiff head tx st) with
      | none | some =>
        rw [show (controls program g head limit p env).mainCheck pub.inputs = _ from h]
        rfl

end LEE.V041.PublicLedgerBridge
