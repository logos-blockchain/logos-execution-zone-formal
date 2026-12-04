import PublicLedgerApply
import ComponentPublicLedger

/-! Translate the fixed preparation and the chain's hidden gate answers for one
live head. Each check returns only a refusal reason; the independent endpoint
and native fee calculation determine the successor public data. -/
set_option autoImplicit false
namespace LEE.V041.PublicLedgerBridge
open SettlementAtomicity
open ReplaySettlement (Entry Envelope Guest Preparation effects tagLog)
open WorkStack (Actor Side)
namespace Ideal
export LEE.Component.PublicLedger (Controls Receipt Ledger Funding mainCells credit step finish onFailure
  endpoint Encoding wireMachine)
end Ideal

abbrev Controls := Ideal.Controls Nat Fault Entry
abbrev Receipt := Ideal.Receipt Nat Fault Nat

def events (program : Actor → Nat) (g : Guest) (log : List Entry) : List Nat :=
  (tagLog .visible log).flatMap fun x => (effects program g x).events

def publications (program : Actor → Nat) (g : Guest) (p : Preparation) (log : List Entry) :=
  (tagLog .visible log).flatMap (fun x => (effects program g x).publications) ++
    p.entries.flatMap (fun x => (effects program g x).publications)

def controls (program : Actor → Nat) (g : Guest) (head : Ledger) (limit : Nat)
    (p : Preparation) (env : Envelope) : Controls :=
  {admission := env.admission
   feeFresh := env.fallback.bind fun fb => if fb.commitment ∈ head.registered then some .staleCommitment else none
   support := fun log => unsupported head env.bindings (publications program g p log)
   mainCheck := fun log => preflight head {
     spends := env.spends, bindings := env.bindings, published := publications program g p log}
   feeCheck := env.fallback.bind fun fb => preflight head {
     spends := [fb.spend],bindings := payerBindings env.bindings fb.crossing}
   externalCheck := none
   funding := match env.fallback with
     | some fb => .proof fb.crossing.recipient fb.crossing.amount
     | none => if env.externalFee then .external else .absent
   limit, overflow := .creditOverflow}

def encoding : Ideal.Encoding FlatRefinement.side Nat Nat Nat Entry :=
  {addresses := {
     toFun := fun n => ⟨.visible n,rfl⟩, invFun := fun a => FlatRefinement.number a.val
     left_inv := fun _ => rfl
     right_inv := fun ⟨a,home⟩ => by cases a <;> first | rfl | contradiction }
   entry := FlatRefinement.logEntry, target
   addressed := fun d _ home => by obtain ⟨_,a,_⟩ := d; cases a <;> first | rfl | contradiction}

def explain (d : Component.WireAttempt.Diagnostic Actor Unit) : Fault :=
  match IdealReplay.diagnostic d with
  | .inl e => ReplaySettlement.fault e
  | .inr bad => .structural bad.offset

def trialRaw : IdealReplay.Observation → Except Fault (List Entry × (Nat → Nat))
  | .error (.inl e) => .error (ReplaySettlement.fault e)
  | .error (.inr bad) => .error (.structural bad.offset)
  | .ok pub => .ok (pub.inputs,pub.state)

/-- The independent component starts with just the observable public data, the
proof word and the actual handler. No activation log or final data is supplied. -/
theorem endpoint_eq {g : Guest} {p : Preparation} (fixed : p.Valid g) (s : Nat → Nat) :
    Ideal.endpoint FlatRefinement.side (fun a => FlatRefinement.program (ReplaySettlement.erase g) a.val)
      encoding.addresses explain encoding.entry s (FlatRefinement.ports p.word) =
    (Tagged.publicRun (ReplaySettlement.erase g) ⟨s,[]⟩ p.word).map
      (fun r => trialRaw (IdealReplay.tagResult r)) := by
  have same := IdealReplay.independent_eq_tagged (ReplaySettlement.erase g) ⟨s,[]⟩ p.word fixed.authentic
  change _ = Part.map (trialRaw ∘ IdealReplay.tagResult) _
  rw [← Part.map_map,← same,IdealReplay.independent,Part.map_map]
  unfold Ideal.endpoint
  congr 1
  funext raw
  cases raw with
  | error e => cases h : IdealReplay.diagnostic e <;> simp [explain,trialRaw,IdealReplay.observe,h]
  | ok pair => rfl

end LEE.V041.PublicLedgerBridge
