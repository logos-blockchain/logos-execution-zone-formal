import ComponentWireAttempt
import ComponentHistory
import SettlementOutcome

/-! # Public guest data across prepared settlement attempts

The ledger contains one natural-valued guest cell per public address. The
private proof, signature state, commitments and spend checks are outside this
state. An attempt carries the checks required to admit and apply its chosen
effect. Checks may refuse; none supplies a successor cell, fee or receipt.
-/
set_option autoImplicit false
namespace LEE.Component.PublicLedger

abbrev Ledger (Addr : Type) := Addr → Nat

inductive Funding (Addr : Type) where
  | absent
  | external
  | proof (recipient : Addr) (amount : Nat)
  deriving DecidableEq, Repr

inductive Receipt (Addr F Ev : Type) where
  | main (events : List Ev)
  | proofFee (cause : F) (recipient : Addr) (amount : Nat)
  | externalFee (cause : F)
  | rejected (cause : F)
  deriving DecidableEq, Repr

variable {Addr F X Ev : Type}

/-- The common receipt forgets only how an accepted fee was funded. -/
def Receipt.outcome : Receipt Addr F Ev → Settlement.Outcome F (List Ev)
  | .main xs => .main xs
  | .proofFee e _ _ | .externalFee e => .reverted e []
  | .rejected e => .rejected e

/-- The branch-specific application checks may consult evidence for state
which the guest balance lookup forgets. They return a refusal reason only.
`support` runs after a successful main guest, before funding selection. -/
structure Controls (Addr F X : Type) where
  admission : Option F
  feeFresh : Option F
  support : List X → Option F
  mainCheck : List X → Option F
  feeCheck : Option F
  externalCheck : Option F
  funding : Funding Addr
  limit : Nat
  overflow : F

/-- Success materializes the actual endpoint values at all activated addresses.
Repeated activations read the same *final* endpoint map for the durable effect. -/
def mainCells [DecidableEq Addr] (target : X → Addr) (pre final : Ledger Addr)
    (log : List X) : Ledger Addr := fun k => if k ∈ log.map target then final k else pre k

/-- Collection uses the original head; the limit applies to the recipient's
entire post-credit balance, including when the amount is zero. -/
def credit [DecidableEq Addr] (s : Ledger Addr) (dst : Addr) (amount : Nat) : Ledger Addr :=
  Function.update s dst (s dst + amount)

def onFailure [DecidableEq Addr] (charged : F → Bool) (s : Ledger Addr)
    (ctl : Controls Addr F X) (cause : F) : Receipt Addr F Ev × Ledger Addr :=
  if !charged cause then (.rejected cause,s) else match ctl.funding with
  | .absent => (.rejected cause,s)
  | .external => match ctl.externalCheck with
    | some e => (.rejected e,s)
    | none => (.externalFee cause,s)
  | .proof dst amount => match ctl.feeFresh with
    | some e => (.rejected e,s)
    | none => if s dst + amount ≤ ctl.limit then match ctl.feeCheck with
      | some e => (.rejected e,s)
      | none => (.proofFee cause dst amount,credit s dst amount)
      else (.rejected ctl.overflow,s)

/-- Run a private-prepared, publicly replayed attempt. An application refusal
never promotes an otherwise successful main to fee-only collection. -/
def finish [DecidableEq Addr] (charged : F → Bool) (target : X → Addr)
    (events : List X → List Ev) (s : Ledger Addr) (ctl : Controls Addr F X) :
    Except F (List X × Ledger Addr) → Receipt Addr F Ev × Ledger Addr
  | .error e => onFailure charged s ctl e
  | .ok (log,final) => match ctl.support log with
    | some e => onFailure charged s ctl e
    | none => match ctl.mainCheck log with
      | some e => (.rejected e,s)
      | none => (.main (events log),mainCells target s final log)

/-- Render the retained main log; fee-mode and rejection data do not depend
on the main event observer. -/
def mapReceipt (events : List X → List Ev) : Receipt Addr F X → Receipt Addr F Ev
  | .main log => .main (events log)
  | .proofFee e dst amount => .proofFee e dst amount
  | .externalFee e => .externalFee e
  | .rejected e => .rejected e

private theorem failure_events [DecidableEq Addr] (charged : F → Bool) (events : List X → List Ev)
    (s : Ledger Addr) (ctl : Controls Addr F X) (cause : F) :
    onFailure (Ev := Ev) charged s ctl cause =
      let q := onFailure (Ev := X) charged s ctl cause
      (mapReceipt events q.1,q.2) := by
  unfold onFailure
  split
  · rfl
  · split
    · rfl
    · split <;> rfl
    · split
      · rfl
      · split
        · split <;> rfl
        · rfl

theorem finish_events [DecidableEq Addr] (charged : F → Bool) (target : X → Addr)
    (events : List X → List Ev) (s : Ledger Addr) (ctl : Controls Addr F X)
    (raw : Except F (List X × Ledger Addr)) :
    finish charged target events s ctl raw =
      let q := finish charged target id s ctl raw
      (mapReceipt events q.1,q.2) := by
  cases raw with
  | error e => exact failure_events ..
  | ok pair =>
    obtain ⟨log,final⟩ := pair
    cases support : ctl.support log with
    | some e => simpa only [finish,support] using failure_events charged events s ctl e
    | none => cases check : ctl.mainCheck log <;> simp [finish,support,check,mapReceipt]

/-- A denied attempt can return immediately even when replay would diverge. -/
def step [DecidableEq Addr] (charged : F → Bool) (target : X → Addr) (events : List X → List Ev)
    (s : Ledger Addr) (ctl : Controls Addr F X) (trial : Part (Except F (List X × Ledger Addr))) :
    Part (Receipt Addr F Ev × Ledger Addr) := match ctl.admission with
  | some e => Part.some (.rejected e,s)
  | none => trial.map (finish charged target events s ctl)

@[simp] theorem denied [DecidableEq Addr] (charged : F → Bool) (target : X → Addr)
    (events : List X → List Ev) (s : Ledger Addr) (ctl : Controls Addr F X) (trial)
    {e} (h : ctl.admission = some e) :
    step charged target events s ctl trial = Part.some (.rejected e,s) := by simp [step,h]

theorem admitted [DecidableEq Addr] (charged : F → Bool) (target : X → Addr)
    (events : List X → List Ev) (s : Ledger Addr) (ctl : Controls Addr F X) (trial)
    (h : ctl.admission = none) : step charged target events s ctl trial =
      trial.map (finish charged target events s ctl) := by simp [step,h]

/-- Public effect permitted by each actual receipt. A main receipt needs a
successful trial witness and installs exactly its final activated cells. A
proof fee needs the declared recipient, original-head capacity and all fee
checks. No alternative successor exists for an external fee or a rejection. -/
def Effect [DecidableEq Addr] (charged : F → Bool) (target : X → Addr) (events : List X → List Ev)
    (s : Ledger Addr) (ctl : Controls Addr F X) (trial : Part (Except F (List X × Ledger Addr)))
    (out : Receipt Addr F Ev × Ledger Addr) : Prop := match out.1 with
  | .main xs => ∃ log final, .ok (log,final) ∈ trial ∧ ctl.support log = none ∧
      ctl.mainCheck log = none ∧ xs = events log ∧ out.2 = mainCells target s final log
  | .proofFee cause dst amount => charged cause = true ∧ ctl.funding = .proof dst amount ∧
      ctl.feeFresh = none ∧ s dst + amount ≤ ctl.limit ∧ ctl.feeCheck = none ∧ out.2 = credit s dst amount
  | .externalFee cause => charged cause = true ∧ ctl.funding = .external ∧
      ctl.externalCheck = none ∧ out.2 = s
  | .rejected _ => out.2 = s

private theorem failed_effect [DecidableEq Addr] (charged : F → Bool) (target : X → Addr)
    (events : List X → List Ev) (s : Ledger Addr) (ctl : Controls Addr F X) (trial) (cause : F) :
    Effect charged target events s ctl trial (onFailure charged s ctl cause) := by
  cases charge : charged cause with
  | false => simp [onFailure,Effect,charge]
  | true =>
    cases funding : ctl.funding with
    | absent => simp [onFailure,Effect,charge,funding]
    | external =>
      cases gate : ctl.externalCheck <;> simp [onFailure,Effect,charge,funding,gate]
    | proof recipient amount =>
      cases fresh : ctl.feeFresh with
      | some e => simp [onFailure,Effect,charge,funding,fresh]
      | none =>
        by_cases room : s recipient + amount ≤ ctl.limit
        · cases gate : ctl.feeCheck <;> simp [onFailure,Effect,charge,funding,fresh,room,gate]
        · simp [onFailure,Effect,charge,funding,fresh,room]

theorem permitted [DecidableEq Addr] (charged : F → Bool) (target : X → Addr)
    (events : List X → List Ev) (s : Ledger Addr) (ctl : Controls Addr F X) (trial out)
    (ran : out ∈ step charged target events s ctl trial) : Effect charged target events s ctl trial out := by
  cases gate : ctl.admission with
  | some e =>
    rw [denied _ _ _ _ _ _ gate] at ran
    cases Part.mem_some_iff.mp ran
    rfl
  | none =>
    rw [admitted _ _ _ _ _ _ gate] at ran
    obtain ⟨raw,used,rfl⟩ := (Part.mem_map_iff _).mp ran
    cases raw with
    | error e => exact failed_effect ..
    | ok p =>
      obtain ⟨log,final⟩ := p
      cases support : ctl.support log with
      | some e => simpa only [finish,support] using failed_effect charged target events s ctl trial e
      | none =>
        cases valid : ctl.mainCheck log with
        | some e => simp [finish,support,valid,Effect]
        | none =>
          simp only [finish,support,valid,Effect]
          exact ⟨log,final,used,support,valid,rfl,rfl⟩

/-- A reader who knows the declared funding can recover the fee mode even
when a zero credit leaves guest data unchanged. Nonempty revert events and
unfunded accepted fees have no such interpretation in this native fragment. -/
def recover (funding : Funding Addr) : Settlement.Outcome F (List Ev) → Option (Receipt Addr F Ev)
  | .main xs => some (.main xs)
  | .rejected cause => some (.rejected cause)
  | .reverted cause [] => match funding with
    | .proof dst amount => some (.proofFee cause dst amount)
    | .external => some (.externalFee cause)
    | .absent => none
  | .reverted _ (_ :: _) => none

theorem recover_receipt [DecidableEq Addr] (charged : F → Bool) (target : X → Addr)
    (events : List X → List Ev) (s : Ledger Addr) (ctl : Controls Addr F X) (trial)
    {r : Receipt Addr F Ev} {final}
    (ran : (r,final) ∈ step charged target events s ctl trial) :
    recover ctl.funding r.outcome = some r := by
  have witnessed := permitted charged target events s ctl trial (r,final) ran
  cases r with
  | main | rejected => rfl
  | proofFee cause dst amount =>
    have mode := witnessed.2.1
    simp [Receipt.outcome,recover,mode]
  | externalFee cause =>
    have mode := witnessed.2.1
    simp [Receipt.outcome,recover,mode]

variable {A M O E : Type}

/-- An actual trial built from the local public endpoint and the offered word.
A reader may use any public log encoding for settlement events. Numbering the
public actors by an equivalence makes the final public lookup lossless. -/
def endpoint [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E (fun _ => Nat))
    (addresses : Addr ≃ {a // side a = true}) (diagnose : WireAttempt.Diagnostic A E → F)
    (entry : Delivery A M × O → X) (s : Ledger Addr) (word : WireAttempt.Word A M) :
    Part (Except F (List X × Ledger Addr)) :=
  (WireAttempt.run side h (fun a => s (addresses.symm a)) word).map fun
    | .error e => .error (diagnose e)
    | .ok (log,final) => .ok (log.map entry,fun k => final (addresses k))

structure Attempt (A M Addr F X : Type) where
  word : WireAttempt.Word A M
  controls : Controls Addr F X

/-- The actor identity of an entry is fixed by the actual delivery. This is a
local representation law for the chosen input log encoding, independent of
any execution, post-state, or validity result. -/
structure Encoding (side : A → Bool) (Addr M O X : Type) where
  addresses : Addr ≃ {a // side a = true}
  entry : Delivery A M × O → X
  target : X → Addr
  addressed : ∀ (d : Delivery A M) (o : O) (home : side d.target = true),
    addresses (target (entry (d,o))) = ⟨d.target,home⟩

/-- Rejections are ordinary history outputs with unchanged public cells.
An admitted divergent public computation has no receipt or successor. -/
def wireMachine [DecidableEq A] [DecidableEq M] [DecidableEq Addr] (side : A → Bool)
    (h : SideHandlers side true M O E (fun _ => Nat)) (enc : Encoding side Addr M O X)
    (diagnose : WireAttempt.Diagnostic A E → F) (charged : F → Bool) (events : List X → List Ev) :
    Open (Attempt A M Addr F X) (Receipt Addr F Ev) Empty (Ledger Addr) := fun s a =>
  (step charged enc.target events s a.controls
    (endpoint side h enc.addresses diagnose enc.entry s a.word)).map Except.ok

end LEE.Component.PublicLedger
