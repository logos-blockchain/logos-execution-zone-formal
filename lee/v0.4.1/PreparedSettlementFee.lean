import ReplaySettlementFees
import PreparedSettlement
import ComponentSettlementBranches
import NativeCreditWire
import ComponentPreparedFee
import PreparedReplayCharge

/-! Common selection projection for an admitted native proof fee after an actual tagged
replay failure. The independent ideal payer subtracts the fee from its original balance.
The public receiver checks its own addition and preserves its other account fields.
Authorization, authentication of the payer opening and the assignment of message IDs to bytes
are interfaces. Application can be tried separately on any ledger head. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement.FeeAgreement
open SettlementAtomicity hiding settle
open SpendBinding (Commitment)
open WorkStack (Actor Call)
namespace Ideal
export LEE.Component.SettlementOutput
  (Schema Journal Delta Stage Fee Payment Selected feeDelta select mem_select_iff Effects)
end Ideal

abbrev schema : Ideal.Schema :=
  ⟨Nat,fun _ => Nat,Table PublicAccount,Nat,Publication,Commitment,Spend,Nat,Nat,Nat × Nat,Unit⟩

instance : DecidableEq schema.Private := instDecidableEqNat
instance : DecidableEq schema.Address := instDecidableEqNat

def journal (env : Envelope) : Ideal.Journal schema := ⟨env.signers,env.notes,env.spends,env.bindings⟩

/-- The input ID denotes fixed bytes. Both actor programs must be native (ID zero),
and the tagged Borsh decoder must accept the 17-byte Credit encoding. -/
def nativeAmount (program : Actor → Nat) (payload : Nat → List UInt8) (d : Call) : Option Nat := do
  let sender ← d.sender
  if program sender ≠ 0 ∨ program (.visible d.receiver) ≠ 0 then none
  else return (← NativeCreditWire.decodeCredit (payload d.message)).val

theorem nativeAmount_rejects_foreign {program payload d sender} (named : d.sender = some sender)
    (foreign : program sender ≠ 0 ∨ program (.visible d.receiver) ≠ 0) :
    nativeAmount program payload d = none := by
  simp [nativeAmount,named,foreign]

def readWrites (base : Table PublicAccount) (writes : List (Nat × PublicAccount)) : Table PublicAccount :=
  fun a => (writes.lookup a).orElse fun _ => base a

/-- The chain postcheck and diff materialization are shared interfaces. The
actor steps and failure offset come from the ideal local endpoint. Its two
additional diagnostics have a structural classification off the authenticated
domain; neither is produced by a privately prepared word. -/
private def trial (program : Actor → Nat) (g : Guest) (head : SettlementAtomicity.Ledger)
    (p : Preparation) (env : Envelope) (store : schema.Store) : IdealReplay.Observation → Except Fault schema.Stage
  | .error (.inr diagnostic) => .error (.structural diagnostic.offset)
  | .error (.inl e) => .error (fault e)
  | .ok pub =>
    let tx := transaction program g p env
    (trialResult program g head tx (.ok pub)).map fun st =>
      ⟨(p.final.state,readWrites store.2 st.writes),⟨st.events,st.published ++ tx.journal.privatePublished⟩,
        st.extraNotes⟩

def main (program : Actor → Nat) (g : Guest) (pre : SettlementAtomicity.Ledger) (p : Preparation)
    (env : Envelope) (store : schema.Store) : Part (Except Fault schema.Stage) :=
  let head := {pre with accounts := store.2 : SettlementAtomicity.Ledger}
  (IdealReplay.independent (erase g) (publicSide head) p.word).map (trial program g head p env store)

/-- Equality includes diverging runs and every first failure. No replay
result is supplied as a hypothesis. -/
theorem main_eq_release {program g pre p env store} (fixed : p.Valid g) :
    main program g pre p env store =
      (let head := {pre with accounts := store.2 : SettlementAtomicity.Ledger}
       let tx := transaction program g p env
       (Tagged.publicRun (erase g) (publicSide head) p.word).map (fun raw =>
         (trialResult program g head tx raw).map fun st =>
           (⟨(p.final.state,readWrites store.2 st.writes),⟨st.events,st.published ++ tx.journal.privatePublished⟩,
                 st.extraNotes⟩ : schema.Stage))) := by
  dsimp only [main]
  rw [IdealReplay.independent_eq_tagged _ _ _ fixed.authentic,Part.map_map]
  congr 1
  funext raw
  cases raw <;> rfl

/-- Forget the source of an ideal refusal and retain its release-facing detail. -/
theorem main_of_error {program g pre p env err} (input : PreparedAttempt g pre p (.error err)) :
    .error (fault err) ∈ main program g pre p env (p.initial.state,pre.accounts) :=
  Part.mem_map (trial program g pre p env (p.initial.state,pre.accounts)) input

open Component.PreparedFee (Cause eligible ofDiagnostic)

private def detail (d : Component.WireAttempt.Diagnostic Actor Unit) : Fault :=
  match IdealReplay.diagnostic d with
  | .inl err => fault err
  | .inr bad => .structural bad.offset

/-- Source-labelled trial at arbitrary live cells. The fee decision uses
the original ideal diagnostic. Successful execution may still be refused
by the chain's publication support check. -/
private def assessedTrial (program : Actor → Nat) (g : Guest) (head : SettlementAtomicity.Ledger)
    (p : Preparation) (env : Envelope) (store : schema.Store) :
    IdealReplay.EndpointResult → Except (Cause Fault) schema.Stage
  | .error d => .error (ofDiagnostic detail d)
  | .ok result => (trial program g head p env store (IdealReplay.observe [] (.ok result))).mapError
      Cause.publication

def assessedMain (program : Actor → Nat) (g : Guest) (pre : SettlementAtomicity.Ledger)
    (p : Preparation) (env : Envelope) (store : schema.Store) : Part (Except (Cause Fault) schema.Stage) :=
  let head := {pre with accounts := store.2 : SettlementAtomicity.Ledger}
  (IdealReplay.endpoint (erase g) (publicSide head) p.word).map (assessedTrial program g head p env store)

/-- Erasing the fee assessment recovers the entire ordinary main, including
its successful stage, first refusal or undefined behavior. -/
theorem assessedMain_detail (program g pre p env store) :
    (assessedMain program g pre p env store).map (Except.mapError Cause.detail) =
      main program g pre p env store := by
  dsimp only [assessedMain,main,IdealReplay.independent]
  rw [Part.map_map,Part.map_map]
  congr 1
  funext raw
  cases raw with
  | error d =>
    simp only [Function.comp_apply,assessedTrial,Except.mapError,Component.PreparedFee.detail_ofDiagnostic,
      detail,IdealReplay.observe]
    cases IdealReplay.diagnostic d <;> rfl
  | ok pair =>
    have eraseSource {X : Type} (result : Except Fault X) :
        (result.mapError Cause.publication).mapError Cause.detail = result := by cases result <;> rfl
    exact eraseSource _

private theorem assessed_diagnostic {d err} (reached : PublicFailure err)
    (observed : IdealReplay.diagnostic d = .inl err) :
    ofDiagnostic detail d = .execution (fault err) := by
  obtain ⟨offset,k⟩ := d
  cases k <;> simp_all [IdealReplay.diagnostic, ofDiagnostic, detail]
  cases reached <;> contradiction

theorem assessed_of_error {program g pre p env err} (fixed : p.Valid g)
    (input : PreparedAttempt g pre p (.error err)) :
    .error (.execution (fault err)) ∈ assessedMain program g pre p env (p.initial.state,pre.accounts) := by
  have tagged := (attempt_iff fixed).mpr input
  obtain ⟨d,ran,observed⟩ := (IdealReplay.first_error_iff fixed.authentic).mp tagged
  have reached := public_failure_of_origins (Tagged.private_success_iff.mp fixed).publicOrigins tagged
  exact (assessed_diagnostic reached observed) ▸ Part.mem_map
    (assessedTrial program g pre p env (p.initial.state,pre.accounts)) ran

/-- Any refused validation publication lacks support at this head. The same
missing support at *application* is a different gate. -/
private theorem postcheck_failure {s tx st e} (failed : postcheck s tx st = some e) :
    ∃ address, e = .unbound address := by
  unfold postcheck unsupported at failed
  cases h : unboundAddress s tx.journal.bindings (st.published ++ tx.journal.privatePublished) with
  | none => simp [h] at failed
  | some a => exact ⟨a,by simpa [h,eq_comm] using failed⟩

/-- Agreement is restricted to causes actually produced by the independently
run endpoint or its validation postcheck. Admission and fee collection errors
are not main causes. -/
theorem reached_main_eligible {program g pre p env store reason} (fixed : p.Valid g)
    (failed : .error reason ∈ assessedMain program g pre p env store) :
    eligible reason = true ∧ reason.detail.charged = true := by
  let head := {pre with accounts := store.2 : SettlementAtomicity.Ledger}
  let tx := transaction program g p env
  obtain ⟨x,ran,eq⟩ := (Part.mem_map_iff _).mp failed
  cases x with
  | error d =>
    change Except.error (ofDiagnostic detail d) = Except.error reason at eq
    cases eq
    have seen := Part.mem_map (IdealReplay.observe (publicSide head).inputs) ran
    change IdealReplay.observe _ (.error d) ∈ IdealReplay.independent (erase g) (publicSide head) p.word at seen
    rw [IdealReplay.independent_eq_tagged _ _ _ fixed.authentic,Part.mem_map_iff] at seen
    obtain ⟨raw,hit,same⟩ := seen
    cases raw with
    | ok s => contradiction
    | error err =>
      have observed : IdealReplay.diagnostic d = .inl err := (Except.error.inj same).symm
      have reached := public_failure_of_origins (Tagged.private_success_iff.mp fixed).publicOrigins hit
      rw [assessed_diagnostic reached observed]
      exact ⟨rfl,reached.charged⟩
  | ok result =>
    obtain ⟨events,cells⟩ := result
    let pub : WorkStack.Side := ⟨fun n => cells ⟨.visible n,rfl⟩,events.map FlatRefinement.logEntry⟩
    let st := stage program g head pub
    change Except.mapError Cause.publication ((trialResult program g head tx (.ok pub)).map _) =
      .error reason at eq
    cases check : postcheck head tx st with
    | none =>
      have ok : trialResult program g head tx (.ok pub) = .ok st := by
        simp only [trialResult,show stage program g head pub = st from rfl,check]
      rw [ok] at eq
      contradiction
    | some e =>
      have bad : trialResult program g head tx (.ok pub) = .error e := by
        simp only [trialResult,show stage program g head pub = st from rfl,check]
      rw [bad] at eq
      cases eq
      obtain ⟨a,rfl⟩ := postcheck_failure check
      exact ⟨rfl,rfl⟩

/-- The policy that consults the release's error table makes the same selection
as the independent policy on every prepared main. This includes unfunded,
external and proof-funded payments, fee failure and divergence. -/
theorem prepared_select_policy {program g pre p env store} (fixed : p.Valid g)
    (payment : Ideal.Payment schema (Cause Fault)) :
    Ideal.select (env.admission.map Cause.gate) eligible payment (journal env)
        (assessedMain program g pre p env) store =
      Ideal.select (env.admission.map Cause.gate) (fun c => c.detail.charged) payment (journal env)
        (assessedMain program g pre p env) store := by
  cases adm : env.admission with
  | some e => simp [Ideal.select,adm]
  | none =>
    simp only [Ideal.select,adm,Option.map]
    apply Part.ext
    intro out
    rw [Part.mem_bind_iff,Part.mem_bind_iff]
    apply exists_congr
    intro result
    cases result with
    | ok => rfl
    | error c =>
      apply and_congr_right
      intro ran
      have both := reached_main_eligible fixed ran
      simp [Component.SettlementOutput.onFailure,both.1,both.2]

def receiverStage (accounts : Table PublicAccount) (c : Credit) :
    Ideal.Stage schema.Public schema.Event schema.Publication schema.Note :=
  let old := (accounts c.recipient).getD {}
  ⟨Function.update accounts c.recipient (some {old with data := old.data + c.amount}),{},[]⟩

def fee (encode : Nat → List UInt8 → List UInt8) (payer : Payer) (amount limit : Nat)
    (fb : Fallback) : Ideal.Fee schema (Cause Fault) where
  payer := payer.owner
  presented := fb.crossing.presentedSender
  spend := payer.spend
  update := fun balance =>
    if amount ≤ balance then
      .ok (balance-amount,.account payer.owner ⟨payer.nextNonce,encode (balance-amount) payer.otherPreData⟩)
    else .error (.gate .creditOverflow)
  replay := fun accounts => Part.some
    (if ((accounts fb.crossing.recipient).getD {}).data + fb.crossing.amount ≤ limit then
      .ok (receiverStage accounts fb.crossing) else .error (.gate .creditOverflow))

def viewIdeal (d : Ideal.Delta schema) := (d.toJournal,d.cells.2,d.output)
def viewRelease (s : SettlementAtomicity.Ledger) (d : Diff) : Ideal.Journal schema × schema.Public × schema.Output :=
  (⟨d.signers,d.notes,d.spends,d.bindings⟩,readWrites s.accounts d.writes,⟨d.events,d.published⟩)

private theorem view_credit (pre : SettlementAtomicity.Ledger) (c : Credit) :
    (receiverStage pre.accounts c).cells = readWrites pre.accounts (creditWrites pre c) := by
  funext a
  unfold creditWrites
  split
  · rename_i unchanged
    by_cases hit : a = c.recipient
    · subst a
      simpa only [readWrites,List.lookup_nil,Option.orElse_none,receiverStage,Function.update_self]
        using unchanged.symm
    · simp [readWrites,receiverStage,hit]
  · by_cases hit : a = c.recipient
    · subst a; simp [readWrites,receiverStage,creditedAccount,nativeRecipient,List.lookup]
    · simp [readWrites,receiverStage,hit,List.lookup,beq_eq_false_iff_ne.mpr hit]

/-- Compare the independent ideal fee choice with every selected release diff field.
The ideal private payer updates from its original balance, all other lanes are framed.
The concrete application is still subject to its own live preflight. -/
theorem native_fee_agreement {program g pre live root limit p env err fb payer amount recipient
    encode payload} (fixed : p.Valid g) (admit : env.admission = none)
    (executed : PreparedAttempt g pre p (.error err))
    (paying : env.fallback = some fb)
    (built : feeOnly encode payer recipient amount (credits (nativeAmount program payload) p.word) = some fb)
    (opening : p.initial.state payer.owner = payer.preBalance)
    (fresh : fb.commitment ∉ pre.registered)
    (fits : (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit) :
    ∃ ideal, .reverted (.execution (fault err)) ideal ∈ Ideal.select (env.admission.map Cause.gate) eligible
        (.proof (fee encode payer amount limit fb)) (journal env) (assessedMain program g pre p env)
        (p.initial.state,pre.accounts) ∧
      ideal.cells.1 = Function.update p.initial.state payer.owner (payer.preBalance-amount) ∧
      viewIdeal ideal = viewRelease pre (feeDiff pre env fb) ∧
      ∀ out, out ∈ ReplaySettlement.settle program g root pre live limit p env ↔
        Application root live (.reverted (fault err) (feeDiff pre env fb)) out := by
  obtain ⟨enough,spend,note,_⟩ := feeOnly_output built
  let st := receiverStage pre.accounts fb.crossing
  let feeProof := fee encode payer amount limit fb
  let delta := Ideal.feeDelta (journal env) feeProof (p.initial.state,pre.accounts)
    (payer.preBalance-amount,fb.commitment) st
  have failed : .error (.execution (fault err)) ∈ assessedMain program g pre p env (p.initial.state,pre.accounts) :=
    assessed_of_error fixed executed
  have charged := reached_main_eligible fixed failed
  have update : feeProof.update (p.initial.state feeProof.payer) =
      .ok (payer.preBalance-amount,fb.commitment) := by simp [feeProof,fee,opening,enough,note]
  have credit : .ok st ∈ feeProof.replay pre.accounts := by
    unfold nativeRecipient at fits
    simp [feeProof,fee,st,fits]
  refine ⟨delta,(Ideal.mem_select_iff (s := schema)).mpr (.fee (by simp [admit]) failed charged.1 rfl update credit),
    rfl,?_,fun _ => native_error_iff admit ((attempt_iff fixed).mpr executed) charged.2 paying fresh fits⟩
  change ((⟨env.signers,[fb.commitment],[payer.spend],payerBindings env.bindings fb.crossing⟩ :
      Ideal.Journal schema),st.cells, ({} : schema.Output)) = _
  dsimp only [viewRelease,feeDiff]
  rw [spend,view_credit]

end LEE.V041.ReplaySettlement.FeeAgreement
