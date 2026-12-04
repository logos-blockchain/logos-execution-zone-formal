import PreparedSettlementFee

/-! # Collection after a refused private-root trial

The observed branch, cause, ordered signer/note/spend/binding rows, public
account updates, events and publications are compared before live application.
Proof evidence opens the original native payer and the fee-only circuit output
when the envelope offers one. An external fee is represented by its authenticated
signer rows; pricing and collection of the external revenue are outside this model.
-/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement.Collection
open SettlementAtomicity hiding settle
open FeeAgreement
open Component.PreparedFee (Cause eligible)
open LEE.Settlement (Outcome)
open private LEE.V041.ReplaySettlement.FeeAgreement.view_credit from PreparedSettlementFee
open FeeAgreement (view_credit)

structure Terms where
  payer : Payer
  recipient : Nat
  amount : Nat
  encode : Nat → List UInt8 → List UInt8
  payload : Nat → List UInt8

/-- When a proof fee is offered, its output must open against the privately
prepared word and original payer. Absence of a proof is a valid funding choice. -/
def AdmittedOffer (terms : Terms) (program : WorkStack.Actor → Nat) (p : Preparation)
    (env : Envelope) : Prop := ∀ fb, env.fallback = some fb →
  feeOnly terms.encode terms.payer terms.recipient terms.amount
    (credits (nativeAmount program terms.payload) p.word) = some fb ∧
  p.initial.state terms.payer.owner = terms.payer.preBalance

/-- Offer a native circuit fee whenever the original balance covers it and
the private boundary includes a matching credit. -/
def offerFromWord (terms : Terms) (program : WorkStack.Actor → Nat) (p : Preparation)
    (env : Envelope) : Envelope :=
  let cs := credits (nativeAmount program terms.payload) p.word
  {env with fallback := feeOnly terms.encode terms.payer terms.recipient terms.amount cs}

theorem offerFromWord_admitted (terms program p env)
    (opening : p.initial.state terms.payer.owner = terms.payer.preBalance) :
    AdmittedOffer terms program p (offerFromWord terms program p env) :=
  fun _ supplied => ⟨supplied,opening⟩

theorem offerFromWord_unavailable (terms program p env) :
    (offerFromWord terms program p env).fallback = none ↔
      terms.payer.preBalance < terms.amount ∨
      (credits (nativeAmount program terms.payload) p.word).reverse.find?
        (fun c => c.recipient == terms.recipient && c.amount == terms.amount) = none :=
  feeOnly_missing_iff

/-- Test the independently computed successor for freshness on the validation
ledger. The old payer cell and original receiver accounts are supplied by the
ideal selector to two separate operations. -/
def proofFee (terms : Terms) (pre : SettlementAtomicity.Ledger) (limit : Nat) (fb : Fallback) :
    Ideal.Fee schema (Cause Fault) :=
  let base := fee terms.encode terms.payer terms.amount limit fb
  {base with update := fun balance => match base.update balance with
    | .error e => .error e
    | .ok next => if next.2 ∈ pre.registered then .error (.gate .staleCommitment) else .ok next}

def payment (terms : Terms) (pre : SettlementAtomicity.Ledger) (env : Envelope) (limit : Nat) :
    Ideal.Payment schema (Cause Fault) :=
  match env.fallback with
  | some fb => .proof (proofFee terms pre limit fb)
  | none => if env.externalFee then .external else .absent

def idealSelect (terms : Terms) (program : WorkStack.Actor → Nat) (g : Guest)
    (pre : SettlementAtomicity.Ledger) (p : Preparation) (env : Envelope) (limit : Nat) :=
  Ideal.select (env.admission.map Cause.gate) eligible (payment terms pre env limit) (journal env)
    (assessedMain program g pre p env) (p.initial.state,pre.accounts)

def taggedSelect (program : WorkStack.Actor → Nat) (g : Guest) (pre : SettlementAtomicity.Ledger)
    (p : Preparation) (env : Envelope) (limit : Nat) : Part (Outcome Fault Diff) :=
  match env.admission with
  | some e => Part.some (.rejected e)
  | none =>
    let tx := transaction program g p env
    (Tagged.publicRun (erase g) (publicSide pre) p.word).map fun raw =>
      selectTrial pre (nativeCredit limit) tx (trialResult program g pre tx raw)

theorem settle_eq_apply (program g root pre live limit p env) :
    ReplaySettlement.settle program g root pre live limit p env =
      (taggedSelect program g pre p env limit).map (applySelected root live) := by
  cases adm : env.admission <;>
    simp [ReplaySettlement.settle,taggedSelect,adm,Part.map_map,finish,Function.comp_def,applySelected]
  rfl

def project {E A F B : Type} (cause : E → F) (effect : A → B) : Outcome E A → Outcome F B
  | .rejected e => .rejected (cause e)
  | .reverted e d => .reverted (cause e) (effect d)
  | .main d => .main (effect d)

/-- Exact branch and full selected release diff once admission and the main
attempt have completed. A stale proof outranks a receiver overflow; either
failure outranks external funding when a proof was presented. -/
def afterFailure (pre : SettlementAtomicity.Ledger) (env : Envelope) (limit : Nat) (e : Fault) :
    Outcome Fault Diff :=
  match env.fallback with
  | none => if env.externalFee then .reverted e {signers := env.signers} else .rejected e
  | some fb =>
    if fb.commitment ∈ pre.registered then .rejected .staleCommitment
    else if (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit then
      .reverted e (feeDiff pre env fb) else .rejected .creditOverflow

private theorem tagged_failure {program g pre p env limit raw reason}
    (admit : env.admission = none) (charge : reason.charged = true)
    (run : raw ∈ Tagged.publicRun (erase g) (publicSide pre) p.word)
    (failed : trialResult program g pre (transaction program g p env) raw = .error reason) :
    taggedSelect program g pre p env limit = Part.some (afterFailure pre env limit reason) := by
  let tx := transaction program g p env
  simp only [taggedSelect,admit,Part.eq_some_iff.mpr run,Part.map_some,failed]
  change Part.some (selectTrial pre (nativeCredit limit) tx (.error reason)) = _
  congr 1
  cases hasFee : env.fallback with
  | none =>
    have absent : tx.fallback = none := hasFee
    cases ext : env.externalFee with
    | false =>
      have sel := SelectionFor.unfunded (s := pre) (replay := nativeCredit limit) (tx := tx)
        (e := reason) admit rfl charge absent (show tx.externalFee = false from ext)
      simpa only [selectResult,show tx.admission = none from admit,afterFailure,hasFee,ext,
        Bool.false_eq_true,if_false] using selectResult_iff.mpr sel
    | true =>
      simpa [afterFailure,hasFee,ext] using
        (selectTrial_external (s := pre) (replay := nativeCredit limit) charge
          (show tx.externalFee = true from ext) absent)
  | some fb =>
    have present : tx.fallback = some fb := hasFee
    by_cases stale : fb.commitment ∈ pre.registered
    · simpa [afterFailure,hasFee,stale] using selectTrial_failed_fallback (tx := tx) charge present
        (show fallbackTrial pre (nativeCredit limit) tx fb = .error .staleCommitment by simp [fallbackTrial,stale])
    · by_cases fits : (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit
      · let st : Stage := {writes := [(fb.crossing.recipient,creditedAccount pre fb.crossing)]}
        have paid : fallbackTrial pre (nativeCredit limit) tx fb = .ok st := by
          unfold nativeRecipient at fits
          simp [fallbackTrial,stale,SettlementAtomicity.trial,nativeCredit,execute,st,creditedAccount,
            nativeRecipient,fits]
          rfl
        simpa only [afterFailure,hasFee,if_neg stale,if_pos fits] using selectTrial_fallback charge present paid
      · have overflow : fallbackTrial pre (nativeCredit limit) tx fb = .error .creditOverflow := by
          unfold nativeRecipient at fits
          simp [fallbackTrial,stale,SettlementAtomicity.trial,nativeCredit,execute,fits]
        simpa [afterFailure,hasFee,stale,fits] using selectTrial_failed_fallback charge present overflow

private theorem assessed_tagged_error {program g pre p env cause} (fixed : p.Valid g)
    (failed : .error cause ∈ assessedMain program g pre p env (p.initial.state,pre.accounts)) :
    ∃ raw, raw ∈ Tagged.publicRun (erase g) (publicSide pre) p.word ∧
      trialResult program g pre (transaction program g p env) raw = .error cause.detail := by
  have same := Part.mem_map (Except.mapError Cause.detail) failed
  rw [assessedMain_detail,main_eq_release fixed,Part.mem_map_iff] at same
  obtain ⟨raw,ran,eq⟩ := same
  refine ⟨raw,ran,?_⟩
  change Except.map _ (trialResult program g pre (transaction program g p env) raw) = .error cause.detail at eq
  cases h : trialResult program g pre (transaction program g p env) raw with
  | ok st => rw [h] at eq; contradiction
  | error e => rw [h] at eq; cases eq; rfl

private theorem ideal_failure {terms program g pre p env limit cause} (offer : AdmittedOffer terms program p env)
    (admit : env.admission = none) (eligibleCause : eligible cause = true)
    (failed : .error cause ∈ assessedMain program g pre p env (p.initial.state,pre.accounts)) :
    (idealSelect terms program g pre p env limit).map (project Cause.detail viewIdeal) =
      Part.some (project id (viewRelease pre) (afterFailure pre env limit cause.detail)) := by
  simp only [idealSelect,Ideal.select,admit,Option.map,Part.eq_some_iff.mpr failed,Part.bind_some,
    Component.SettlementOutput.onFailure,eligibleCause,if_true]
  cases hasFee : env.fallback with
  | none =>
    cases ext : env.externalFee <;>
      simp [payment,afterFailure,hasFee,ext,project,Component.SettlementOutput.externalDelta,
        viewIdeal,viewRelease,journal,readWrites]
    rfl
  | some fb =>
    obtain ⟨built,opening⟩ := offer fb hasFee
    obtain ⟨enough,spend,note,_⟩ := feeOnly_output built
    let next := terms.payer.preBalance - terms.amount
    have updated : (fee terms.encode terms.payer terms.amount limit fb).update (p.initial.state terms.payer.owner) =
        .ok (next,fb.commitment) := by simp [fee,opening,enough,note,next]
    by_cases stale : fb.commitment ∈ pre.registered
    · simp [payment,afterFailure,hasFee,proofFee,fee,opening,enough,← note,stale,project,Cause.detail]
    · by_cases fits : (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit
      · simp only [payment,hasFee,proofFee,show (fee terms.encode terms.payer terms.amount limit fb).payer =
            terms.payer.owner from rfl,updated,Except.bind,if_neg stale,afterFailure,if_pos fits]
        unfold nativeRecipient at fits
        simp [fee,fits,project,viewIdeal,viewRelease,journal,Component.SettlementOutput.feeDelta,
          feeDiff,view_credit,spend,payerBindings]
        exact ⟨rfl,rfl⟩
      · unfold nativeRecipient at fits
        simp [payment,afterFailure,hasFee,proofFee,fee,opening,enough,← note,stale,fits,nativeRecipient,project,Cause.detail]

/-- For every admitted failed replay or publication postcheck, the independent
ideal selector and the tagged selector agree on the branch, cause and fee
effects. Application of that exact diff is still required at the live head. -/
theorem collection_agreement {terms program g pre p env limit cause} (fixed : p.Valid g)
    (offer : AdmittedOffer terms program p env) (admit : env.admission = none)
    (failed : .error cause ∈ assessedMain program g pre p env (p.initial.state,pre.accounts)) :
    let chosen := afterFailure pre env limit cause.detail
    (idealSelect terms program g pre p env limit).map (project Cause.detail viewIdeal) =
        (taggedSelect program g pre p env limit).map (project id (viewRelease pre)) ∧
    taggedSelect program g pre p env limit = Part.some chosen ∧
    ∀ root live, ReplaySettlement.settle program g root pre live limit p env = Part.some (applySelected root live chosen) := by
  obtain ⟨raw,ran,err⟩ := assessed_tagged_error fixed failed
  have ch := reached_main_eligible fixed failed
  have rel := tagged_failure (limit := limit) admit ch.2 ran err
  refine ⟨?_,rel,?_⟩
  · rw [rel,Part.map_some]; exact ideal_failure offer admit ch.1 failed
  · intro root live; rw [settle_eq_apply,rel,Part.map_some]

/-- A successfully selected proof fee debits exactly the original payer cell.
The reconstructed successor commitment, spend and public credit are the
ones visible in the selected release diff. -/
theorem proof_payer {terms program g pre p env limit cause fb} (fixed : p.Valid g)
    (offer : AdmittedOffer terms program p env) (admit : env.admission = none)
    (failed : .error cause ∈ assessedMain program g pre p env (p.initial.state,pre.accounts))
    (presented : env.fallback = some fb) (fresh : fb.commitment ∉ pre.registered)
    (fits : (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit) :
    ∃ delta, idealSelect terms program g pre p env limit = Part.some (.reverted cause delta) ∧
      delta.cells.1 = Function.update p.initial.state terms.payer.owner (terms.payer.preBalance-terms.amount) ∧
      viewIdeal delta = viewRelease pre (feeDiff pre env fb) := by
  obtain ⟨built,opening⟩ := offer fb presented
  obtain ⟨enough,_,note,_⟩ := feeOnly_output built
  have eligibleCause := (reached_main_eligible fixed failed).1
  let before : schema.Store := (p.initial.state,pre.accounts)
  let delta := Ideal.feeDelta (journal env) (proofFee terms pre limit fb) before
    (terms.payer.preBalance-terms.amount,fb.commitment) (receiverStage pre.accounts fb.crossing)
  have updated : (proofFee terms pre limit fb).update (p.initial.state terms.payer.owner) =
      .ok (terms.payer.preBalance-terms.amount,fb.commitment) := by
    simp [proofFee,fee,opening,enough,← note,fresh]
  have ok : idealSelect terms program g pre p env limit = Part.some (.reverted cause delta) := by
    unfold nativeRecipient at fits
    simp only [idealSelect,Ideal.select,admit,Option.map,Part.eq_some_iff.mpr failed,Part.bind_some,
      Component.SettlementOutput.onFailure,eligibleCause,if_true,payment,presented]
    have applied : (proofFee terms pre limit fb).update (p.initial.state (proofFee terms pre limit fb).payer) =
        .ok (terms.payer.preBalance-terms.amount,fb.commitment) := updated
    rw [applied]
    simp [proofFee,fee,fits,delta,before]
  have projected := ideal_failure (limit := limit) offer admit eligibleCause failed
  rw [ok,Part.map_some] at projected
  refine ⟨delta,ok,rfl,?_⟩
  simpa [afterFailure,presented,fresh,fits,project] using projected

private theorem applied_revert_iff {root live choice e final events} :
    applySelected root live choice = .reverted e (final,events) ↔
      ∃ d, choice = .reverted e d ∧ Applied root live d final events := by
  rw [application_iff]
  constructor
  · intro app; cases app with | reverted ok => exact ⟨_,rfl,ok⟩
  · rintro ⟨d,rfl,ok⟩; exact .reverted ok

/-- Collection reaches the durable ledger exactly for an applicable external
signer-only diff or an applicable proof fee with a fresh successor and a live
receiver that can accept the credit at validation. The application head may
differ and must accept the exact selected diff. -/
theorem collected_iff {terms program g pre live root p env limit cause final events}
    (fixed : p.Valid g) (offer : AdmittedOffer terms program p env) (admit : env.admission = none)
    (failed : .error cause ∈ assessedMain program g pre p env (p.initial.state,pre.accounts)) :
    .reverted cause.detail (final,events) ∈ ReplaySettlement.settle program g root pre live limit p env ↔
      (env.fallback = none ∧ env.externalFee = true ∧ Applied root live {signers := env.signers} final events) ∨
      ∃ fb, env.fallback = some fb ∧ fb.commitment ∉ pre.registered ∧
        (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit ∧
        Applied root live (feeDiff pre env fb) final events := by
  rw [(collection_agreement (limit := limit) fixed offer admit failed).2.2 root live,Part.mem_some_iff,
    eq_comm,applied_revert_iff]
  cases presented : env.fallback with
  | none => cases ext : env.externalFee <;> simp [afterFailure,presented,ext]
  | some fb =>
    by_cases stale : fb.commitment ∈ pre.registered
    · simp [afterFailure,presented,stale]
    · by_cases fits : (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit <;>
        simp [afterFailure,presented,stale,fits]

private def embedStage (pre : SettlementAtomicity.Ledger) (p : Preparation) (tx : Tx) (st : Stage) : schema.Stage :=
  ⟨(p.final.state,readWrites pre.accounts st.writes),⟨st.events,st.published ++ tx.journal.privatePublished⟩,
    st.extraNotes⟩

private theorem read_net (pre : SettlementAtomicity.Ledger) (ws : List (Nat × PublicAccount)) :
    readWrites pre.accounts (netWrites pre ws) = readWrites pre.accounts ws := by
  funext a
  simp only [readWrites,netWrites_lookup]
  cases hit : ws.lookup a with
  | none => rfl
  | some v => by_cases same : pre.accounts a = some v <;> simp [same]

/-- Unconditional equality of partial selector observations. The comparison
includes early admission denial, successful mains, every collection path and
replay divergence. Main writes are compared as account tables after their
application to the validation head. Signer rotations remain explicit rows. -/
theorem selector_agreement {terms program g pre p env limit} (fixed : p.Valid g)
    (offer : AdmittedOffer terms program p env) :
    (idealSelect terms program g pre p env limit).map (project Cause.detail viewIdeal) =
      (taggedSelect program g pre p env limit).map (project id (viewRelease pre)) := by
  let tx := transaction program g p env
  let store : schema.Store := (p.initial.state,pre.accounts)
  let assessed := assessedMain program g pre p env store
  let tagged := Tagged.publicRun (erase g) (publicSide pre) p.word
  have coupled : assessed.map (Except.mapError Cause.detail) =
      tagged.map (fun raw => (trialResult program g pre tx raw).map (embedStage pre p tx)) :=
    (assessedMain_detail program g pre p env store).trans (main_eq_release fixed)
  cases adm : env.admission with
  | some e => simp [idealSelect,taggedSelect,Ideal.select,adm,project,Cause.detail]
  | none =>
    rcases Part.eq_none_or_eq_some tagged with diverges | ⟨raw,ran⟩
    · rw [diverges,Part.map_none] at coupled
      have absent : assessed = Part.none := Part.eq_none_iff.mpr fun x hit =>
        Part.not_mem_none _ (coupled ▸ Part.mem_map (Except.mapError Cause.detail) hit)
      simp only [idealSelect,taggedSelect,Ideal.select,adm,Option.map,← show assessed =
        assessedMain program g pre p env (p.initial.state,pre.accounts) from rfl,absent,Part.bind_none,
        ← show tagged = Tagged.publicRun (erase g) (publicSide pre) p.word from rfl,diverges,Part.map_none]
    · rw [ran,Part.map_some] at coupled
      obtain ⟨answer,seen,eq⟩ := (Part.mem_map_iff _).mp (Part.eq_some_iff.mp coupled)
      cases answer with
      | error cause => exact (collection_agreement fixed offer adm seen).1
      | ok stage =>
        cases result : trialResult program g pre tx raw with
        | error => rw [result] at eq; contradiction
        | ok st =>
          rw [result] at eq
          cases eq
          have yes := Part.eq_some_iff.mpr seen
          change assessedMain program g pre p env (p.initial.state,pre.accounts) = _ at yes
          change Tagged.publicRun (erase g) (publicSide pre) p.word = _ at ran
          simp only [idealSelect,Ideal.select,adm,Option.map,yes,Part.bind_some,taggedSelect,ran,Part.map_some]
          change Part.some (Outcome.main (viewIdeal (Component.SettlementOutput.mainDelta (journal env)
            (embedStage pre p tx st)))) =
              Part.some (project id (viewRelease pre) (selectTrial pre (nativeCredit limit) tx
                (trialResult program g pre tx raw)))
          rw [result]
          change Part.some (Outcome.main (_,readWrites pre.accounts st.writes,_)) =
            Part.some (Outcome.main (_,readWrites pre.accounts (netWrites pre st.writes),_))
          rw [read_net]
          rfl

end LEE.V041.ReplaySettlement.Collection
