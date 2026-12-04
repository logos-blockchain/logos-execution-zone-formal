import ComponentHistory
import PreparedReplayCharge
import SettlementSpend

/-! Same-head ledger histories for arbitrary valid private preparations. The chain
interface supplies admission, publication support, diff materialization, proof-fee
validation and application. The atomic specification runs the independent public
endpoint on the current ledger. Every refused prepared trial proceeds to its
funding choice. A receipt is an output even when the transaction rejects. -/
set_option autoImplicit false
namespace LEE.V041.PreparedLedger
open ReplaySettlement (Guest Preparation Envelope PreparedAttempt transaction trialResult)
open SettlementAtomicity (Fault Diff Ledger SelectionFor Application Applied)
open LEE.Settlement (Outcome)

structure Context where
  guest : Guest
  program : WorkStack.Actor → Nat
  root : List SpendBinding.Commitment → Nat
  feeLimit : Nat
  admission : Ledger → Preparation → Envelope → Option Fault := fun _ _ e => e.admission

structure Attempt (g : Guest) where
  preparation : Preparation
  valid : preparation.Valid g
  envelope : Envelope

def envelopeAt (c : Context) (s : Ledger) (a : Attempt c.guest) : Envelope :=
  {a.envelope with admission := c.admission s a.preparation a.envelope}

abbrev Receipt := Outcome Fault (List Nat)
abbrev Result := Outcome Fault (Ledger × List Nat)

def record (head : Ledger) : Result → Receipt × Ledger
  | .main (f,xs) => (.main xs,f)
  | .reverted e (f,xs) => (.reverted e xs,f)
  | .rejected e => (.rejected e,head)

def release (c : Context) : Component.Open (Attempt c.guest) Receipt Empty Ledger := fun s a =>
  (ReplaySettlement.settle c.program c.guest c.root s s c.feeLimit a.preparation (envelopeAt c s a)).map
    (fun out => .ok (record s out))

/-- Choice after admission and execution. Proof-funded collection replays at
the original head and takes priority over an external signer. A refused
collection reports its own cause. -/
def preparedChoice (head : Ledger) (feeLimit : Nat) (tx : SettlementAtomicity.Tx) :
    Except Fault SettlementAtomicity.Stage → Outcome Fault Diff
  | .ok stage => .main (SettlementAtomicity.mainDiff head tx stage)
  | .error cause =>
    match tx.fallback with
    | none => if tx.externalFee then .reverted cause {signers := tx.signers} else .rejected cause
    | some fee =>
      match SettlementAtomicity.fallbackTrial head (SettlementAtomicity.nativeCredit feeLimit) tx fee with
      | .error refused => .rejected refused
      | .ok stage => .reverted cause {
          signers := tx.signers, writes := SettlementAtomicity.netWrites head stage.writes,
          notes := fee.commitment :: stage.extraNotes, spends := [fee.spend],
          events := stage.events, published := stage.published,
          bindings := SettlementAtomicity.payerBindings tx.journal.bindings fee.crossing }

/-- The endpoint's actual refusal or the validation head's missing publication
support supplies the eligibility fact solely for comparing the selectors. -/
private theorem trial_error_charged {c : Context} {s} {a : Attempt c.guest} {raw e}
    (attempt : PreparedAttempt c.guest s a.preparation raw)
    (failed : trialResult c.program c.guest s (transaction c.program c.guest a.preparation
      (envelopeAt c s a)) raw = .error e) : e.charged = true := by
  cases raw with
  | error err =>
    cases failed
    exact ReplaySettlement.prepared_replay_charged a.valid ((ReplaySettlement.attempt_iff a.valid).mpr attempt)
  | ok pub =>
    let j := (transaction c.program c.guest a.preparation (envelopeAt c s a)).journal
    let st := ReplaySettlement.stage c.program c.guest s pub
    cases missing : SettlementAtomicity.unboundAddress s j.bindings (st.published ++ j.privatePublished) with
    | none =>
      simp only [trialResult,ReplaySettlement.postcheck,SettlementAtomicity.unsupported] at failed
      rw [missing] at failed; contradiction
    | some address =>
      simp only [trialResult,ReplaySettlement.postcheck,SettlementAtomicity.unsupported] at failed
      rw [missing] at failed; cases failed; rfl

/-- Agreement is specific to a completed, admitted, independently attempted
main. The preparation and public head can vary independently. -/
theorem preparedChoice_iff_selection {c s a raw chosen}
    (admit : (envelopeAt c s a).admission = none)
    (attempt : PreparedAttempt c.guest s a.preparation raw) :
    let tx := transaction c.program c.guest a.preparation (envelopeAt c s a)
    let result := trialResult c.program c.guest s tx raw
    preparedChoice s c.feeLimit tx result = chosen ↔
      SelectionFor s (SettlementAtomicity.nativeCredit c.feeLimit) tx result chosen := by
  dsimp only
  let tx := transaction c.program c.guest a.preparation (envelopeAt c s a)
  let result := trialResult c.program c.guest s tx raw
  have openGate : tx.admission = none := admit
  have contract : SelectionFor s (SettlementAtomicity.nativeCredit c.feeLimit) tx result
      (preparedChoice s c.feeLimit tx result) := by
    cases h : result with
    | ok st => exact .main openGate rfl
    | error e =>
      have charge := trial_error_charged attempt h
      cases proof : tx.fallback with
      | none =>
        cases ext : tx.externalFee with
        | false =>
          simp only [preparedChoice,proof,ext,Bool.false_eq_true,if_false]
          exact .unfunded openGate rfl charge proof ext
        | true =>
          simp only [preparedChoice,proof,ext,if_true]
          exact .external openGate rfl charge proof ext
      | some fee =>
        cases paid : SettlementAtomicity.fallbackTrial s (SettlementAtomicity.nativeCredit c.feeLimit) tx fee with
        | error refusal =>
          simp only [preparedChoice,proof,paid]
          exact .failedFallback openGate rfl charge proof paid
        | ok stage =>
          simp only [preparedChoice,proof,paid]
          exact .fallback openGate rfl charge proof paid
  exact ⟨fun eq => eq ▸ contract,fun sel =>
    (SettlementAtomicity.selectResult_iff.mpr contract).symm.trans (SettlementAtomicity.selectResult_iff.mpr sel)⟩

/-- Admission can terminate before the public endpoint is driven. Otherwise
its trial fixes the funding decision and every field of the selected diff. -/
inductive Decision (c : Context) (s : Ledger) (a : Attempt c.guest) : Outcome Fault Diff → Prop where
  | denied {e} : (envelopeAt c s a).admission = some e → Decision c s a (.rejected e)
  | executed {raw chosen} : (envelopeAt c s a).admission = none →
      PreparedAttempt c.guest s a.preparation raw →
      (let tx := transaction c.program c.guest a.preparation (envelopeAt c s a)
       preparedChoice s c.feeLimit tx (trialResult c.program c.guest s tx raw) = chosen) →
      Decision c s a chosen

def Atomic (c : Context) (s : Ledger) (a : Attempt c.guest) (out : Result) : Prop :=
  ∃ choice, Decision c s a choice ∧ Application c.root s choice out

theorem atomic_iff {c s a out} :
    Atomic c s a out ↔ out ∈ ReplaySettlement.settle c.program c.guest c.root s s c.feeLimit
      a.preparation (envelopeAt c s a) := by
  rw [ReplaySettlement.prepared_settle_iff a.valid]
  constructor
  · rintro ⟨choice,dec,apply⟩
    cases dec with
    | denied denied => cases apply; exact .inl ⟨_,denied,rfl⟩
    | executed admit attempt sel =>
      exact .inr ⟨admit,_,_,attempt,(preparedChoice_iff_selection admit attempt).mp sel,apply⟩
  · rintro (⟨e,denied,rfl⟩ | ⟨admit,raw,d,attempt,sel,apply⟩)
    · exact ⟨_,.denied denied,.rejected⟩
    · exact ⟨d,.executed admit attempt ((preparedChoice_iff_selection admit attempt).mpr sel),apply⟩

private theorem decision_unique {c s a d₁ d₂} (one : Decision c s a d₁) (two : Decision c s a d₂) : d₁ = d₂ := by
  cases one with
  | denied h =>
    cases two with
    | denied k => cases h.symm.trans k; rfl
    | executed k _ _ => cases h.symm.trans k
  | executed h first pick =>
    cases two with
    | denied k => cases h.symm.trans k
    | executed _ second pick' =>
      have eq := IdealReplay.tagResult_injective (Part.mem_unique first second)
      cases eq
      exact pick.symm.trans pick'

theorem Atomic.unique {c s a o₁ o₂} (one : Atomic c s a o₁) (two : Atomic c s a o₂) : o₁ = o₂ := by
  obtain ⟨_,d₁,app₁⟩ := one
  obtain ⟨_,d₂,app₂⟩ := two
  cases decision_unique d₁ d₂
  exact (SettlementAtomicity.application_iff.mpr app₁).symm.trans (SettlementAtomicity.application_iff.mpr app₂)

/-- The domain is the existence of an atomic outcome. The preceding functionality
proof uses determinism of the endpoint, funding choice and chain application. -/
noncomputable def atomic (c : Context) : Component.Open (Attempt c.guest) Receipt Empty Ledger :=
  fun s a => ⟨∃ out, Atomic c s a out, fun h => .ok (record s h.choose)⟩

theorem mem_atomic {c s a result} :
    result ∈ atomic c s a ↔ ∃ out, Atomic c s a out ∧ result = .ok (record s out) := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨_,h.choose_spec,rfl⟩
  · rintro ⟨out,step,rfl⟩
    have existsOut : ∃ out, Atomic c s a out := ⟨out,step⟩
    exact ⟨existsOut,congrArg (fun r => Except.ok (ε := Empty) (record s r))
      (Atomic.unique existsOut.choose_spec step)⟩

/-- Both components use the chain's ledger representation. Their execution domains
and every ordered receipt are observable, including a rejection's cause. -/
theorem ledger_hom (c : Context) : Component.Commutes id (release c) (atomic c) := by
  intro s a
  apply Part.ext
  intro out
  rw [mem_atomic,release,Part.map_map,Part.mem_map_iff]
  constructor
  · rintro ⟨r,step,rfl⟩
    exact ⟨r,atomic_iff.mp step,rfl⟩
  · rintro ⟨r,ran,rfl⟩
    exact ⟨r,atomic_iff.mpr ran,rfl⟩

theorem settlement_order (c : Context) (s : Ledger) (attempts : List (Attempt c.guest)) :
    Component.history (atomic c) s attempts = Component.history (release c) s attempts := by
  have h := (ledger_hom c).history s attempts
  have ident : @Component.mapState Ledger Ledger (List Receipt) Empty id = id := by
    funext out
    cases out <;> rfl
  simpa only [id_eq,ident,Part.map_id'] using h

private theorem applied_fresh {root s d t xs} (ok : Applied root s d t xs)
    (unique : s.spent.Nodup) : t.spent.Nodup := by
  obtain ⟨distinct,unused⟩ := SettlementAtomicity.preflight_spends ok.checked
  rw [ok.spent,List.nodup_append]
  refine ⟨distinct,unique,?_⟩
  intro n mem
  obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp mem
  exact (unused row inRows).1

/-- Application freshness is sufficient along arbitrary finite histories, even if
a fee-only revert consumes a predecessor or a selected diff fails preflight. -/
theorem spent_once {c s attempts receipts t} (start : s.spent.Nodup)
    (run : .ok (receipts,t) ∈ Component.history (release c) s attempts) : t.spent.Nodup := by
  rw [← settlement_order] at run
  apply Component.history_invariant (p := atomic c) (fun head => head.spent.Nodup) _ start run
  intro head a receipt next unique ran
  obtain ⟨out,⟨_,_,app⟩,eq⟩ := mem_atomic.mp ran
  cases app with
  | main ok | reverted ok => cases eq; exact applied_fresh ok unique
  | rejected | mainRejected | revertRejected => cases eq; exact unique

end LEE.V041.PreparedLedger
