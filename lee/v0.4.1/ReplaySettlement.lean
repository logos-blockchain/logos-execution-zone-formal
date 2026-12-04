import TaggedPublic
import TaggedPrivate
import SettlementAtomicity
import SettlementEffects
import Mathlib.Data.Nat.Pairing

/-! Execution-to-settlement projection for a canonical private root and declared actors.
Guest effects here are events and unpromoted, clear deferred messages. Public cell data,
event payloads and symbolic actor/program identifiers are naturals. Input validity, spending
proofs, fee proof construction and metering are outside this unmetered guest fragment.
The selector's validation and application ledgers may differ. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement
open WorkStack (Actor Call Side Token)
open SettlementAtomicity
open LEE.Settlement (Outcome)
open LEE.Component.SettlementOutput (Effects)
open SpendBinding (Commitment)

structure Deferred where
  destination : Nat × Nat
  payload : List UInt8

structure Response where
  step : WorkStack.Response
  events : List Nat := []
  deferred : List Deferred := []

abbrev Guest := Actor → Call → Nat → Option Response
abbrev Entry := Call × Nat

def erase (g : Guest) : WorkStack.Handler := fun a d before => (g a d before).map Response.step

def idOf : Actor → Nat
  | .hidden id | .visible id => id

/-- The modeled guest supplies destinations and payloads. The runtime supplies the emitter
and its program. Pairing is the receipt's injective encoding of program and event payload. -/
def responseEffects (program : Actor → Nat) (a : Actor) (response : Response) :
    Effects Nat Publication :=
  ⟨response.events.map (Nat.pair (program a)), response.deferred.map fun m =>
    ⟨⟨(idOf a, program a),m.destination,m.payload⟩,none⟩⟩

def effects (program : Actor → Nat) (g : Guest) (entry : Actor × Entry) :
    Effects Nat Publication :=
  let (a,d,before) := entry
  ((g a d before).map (responseEffects program a)).getD {}

/-- The dispatch's actual control messages, cell update and reconstructed effects all
come from one successful response, evaluated at exactly the prestate appended to the log. -/
theorem dispatch_response {g place d s u sent}
    (fired : WorkStack.dispatch (erase g) place d s = some (u,sent)) (program) :
    ∃ out, g (place d.receiver) d (s.state d.receiver) = some out ∧
      u.inputs = s.inputs ++ [(d,s.state d.receiver)] ∧
      u.state d.receiver = out.step.post ∧
      sent = out.step.sends.map (WorkStack.enqueue (place d.receiver)) ∧
      effects program g (place d.receiver,d,s.state d.receiver) =
        responseEffects program (place d.receiver) out := by
  cases guest : g (place d.receiver) d (s.state d.receiver) with
  | none => simp [WorkStack.dispatch,erase,guest] at fired
  | some out =>
    simp [WorkStack.dispatch,erase,guest] at fired
    obtain ⟨rfl,rfl⟩ := fired
    exact ⟨out,rfl,rfl,by simp,rfl,by simp [effects,guest]⟩

def tagLog (place : Nat → Actor) (log : List Entry) := log.map fun e => (place e.1.receiver,e)

structure Preparation where
  receiver : Nat
  message : Nat
  initial : Side
  groups : List (List Call)
  word : List Token
  final : Side

def Preparation.Valid (p : Preparation) (g : Guest) : Prop :=
  .ok (p.word,p.final) ∈ Tagged.privateRun (erase g) p.receiver p.message p.initial p.groups

def Preparation.entries (p : Preparation) := tagLog .hidden (p.final.inputs.drop p.initial.inputs.length)

/-- The caller supplies admission, signers, notes, spends, recovery bindings and fee evidence.
The general execution theorem relates the prepared word and private publications to the
guest run. The single-account circuit projection derives its note and spend separately. -/
structure Envelope where
  admission : Option Fault := none
  signers : List (Nat × Nat) := []
  notes : List Commitment := []
  spends : List Spend := []
  bindings : List Binding := []
  externalFee : Bool := false
  fallback : Option Fallback := none

def transaction (program : Actor → Nat) (g : Guest) (p : Preparation) (env : Envelope) : Tx :=
  let journal : Journal := {
    notes := env.notes
    spends := env.spends
    bindings := env.bindings
    privatePublished := p.entries.flatMap fun x => (effects program g x).publications }
  { admission := env.admission, signers := env.signers, externalFee := env.externalFee,
    fallback := env.fallback, journal := journal }

def publicSide (head : Ledger) : Side := ⟨fun id => ((head.accounts id).getD {}).data,[]⟩

def stage (program : Actor → Nat) (g : Guest) (head : Ledger) (out : Side) : Stage :=
  let publicLog := tagLog .visible out.inputs
  { writes := out.inputs.reverse.map fun e =>
      let id := e.1.receiver
      (id,{(head.accounts id).getD {} with data := out.state id}),
    events := publicLog.flatMap fun x => (effects program g x).events,
    published := publicLog.flatMap fun x => (effects program g x).publications }

/-- Lookup failure of an ordinary modeled child guest is a chargeable execution error.
The final four cases have no tagged counterpart on a well-formed public execution of a
prepared private word (private prediction diagnostics and absent canonical sender). -/
def fault : Tagged.Error → Fault
  | .boundaryMismatch n => .boundaryMismatch n
  | .crossMessageMismatch n => .crossMessageMismatch n
  | .incompleteBoundary => .incompleteBoundary
  | .handler a => .chargeable (Nat.pair 0 (idOf a))
  | .missingPredictions n => .chargeable (Nat.pair 1 n)
  | .unusedPredictions => .chargeable (Nat.pair 2 0)
  | .undeclaredSender _ => .chargeable (Nat.pair 3 0)
  | .missingSender => .structural 0

def postcheck (s : Ledger) (tx : Tx) (st : Stage) :=
  unsupported s tx.journal.bindings (st.published ++ tx.journal.privatePublished)

def trialResult (program : Actor → Nat) (g : Guest) (pre : Ledger) (tx : Tx) :
    Except Tagged.Error Side → Except Fault Stage
  | .error e => .error (fault e)
  | .ok pub =>
    let st := stage program g pre pub
    match postcheck pre tx st with
    | none => .ok st
    | some e => .error e

def finish (program : Actor → Nat) (g : Guest) (root : List Commitment → Nat)
    (pre live : Ledger) (feeLimit : Nat) (tx : Tx) (run : Except Tagged.Error Side) :=
  applySelected root live (selectTrial pre (nativeCredit feeLimit) tx (trialResult program g pre tx run))

/-- Admission can reject even if the guest would diverge. A selected main or fee-only diff
must pass application preflight at the application head before its outputs become durable. -/
def settle (program : Actor → Nat) (g : Guest) (root : List Commitment → Nat)
    (pre live : Ledger) (feeLimit : Nat) (p : Preparation) (env : Envelope) :
    Part (Outcome Fault (Ledger × List Nat)) :=
  match env.admission with
  | some e => Part.some (.rejected e)
  | none => Part.map (finish program g root pre live feeLimit (transaction program g p env))
      (Tagged.publicRun (erase g) (publicSide pre) p.word)

theorem of_run {program g root pre live feeLimit p env result}
    (admitted : env.admission = none)
    (run : result ∈ Tagged.publicRun (erase g) (publicSide pre) p.word) :
    finish program g root pre live feeLimit (transaction program g p env) result ∈
      settle program g root pre live feeLimit p env := by
  simpa only [settle,admitted] using Part.mem_map (finish program g root pre live feeLimit
    (transaction program g p env)) run

theorem admission_first {program g root pre live feeLimit p env e}
    (reject : env.admission = some e) :
    settle program g root pre live feeLimit p env = Part.some (.rejected e) := by simp [settle,reject]

theorem finite_outcome {program g root pre live feeLimit p env}
    (finite : ∃ result, result ∈ Tagged.publicRun (erase g) (publicSide pre) p.word) :
    ∃! result, result ∈ settle program g root pre live feeLimit p env := by
  obtain ⟨result,run⟩ := finite
  cases eq : env.admission with
  | none => exact ⟨_,of_run eq run,fun _ hit => Part.mem_unique hit (of_run eq run)⟩
  | some e => simp [settle,eq]

private theorem applied_main_iff {root live chosen f xs} :
    applySelected root live chosen = .main (f,xs) ↔
      ∃ d, chosen = .main d ∧ Applied root live d f xs := by
  constructor
  · intro ok
    cases application_iff.mp ok with | main accepted => exact ⟨_,rfl,accepted⟩
  · rintro ⟨d,rfl,ok⟩; exact application_iff.mpr (.main ok)

theorem main_iff {program g root pre live feeLimit p env f xs} :
    .main (f,xs) ∈ settle program g root pre live feeLimit p env ↔
      env.admission = none ∧ ∃ pub, .ok pub ∈ Tagged.publicRun (erase g) (publicSide pre) p.word ∧
        postcheck pre (transaction program g p env) (stage program g pre pub) = none ∧
        Applied root live (mainDiff pre (transaction program g p env) (stage program g pre pub)) f xs := by
  cases admit : env.admission with
  | some e => simp [settle,admit]
  | none =>
    simp only [settle,admit,Part.mem_map_iff,true_and]
    constructor
    · rintro ⟨result,run,eq⟩
      obtain ⟨d,chosen,applied⟩ := applied_main_iff.mp eq
      obtain ⟨st,trial,rfl⟩ := selectTrial_main_iff.mp chosen
      cases result with
      | error err => cases trial
      | ok pub =>
        cases bound : postcheck pre (transaction program g p env) (stage program g pre pub) with
        | some e => simp [trialResult,bound] at trial
        | none => simp [trialResult,bound] at trial; subst st; exact ⟨pub,run,bound,applied⟩
    · rintro ⟨pub,run,bound,applied⟩
      exact ⟨_,run,by simpa [finish,trialResult,bound,selectTrial] using
        (application_iff.mpr (Application.main applied))⟩

end LEE.V041.ReplaySettlement
