import IdealReplayAgreementCore
import PreparedSettlementFee
import ReplaySettlementThreshold

/-! The same prepared threshold word is driven directly by the independent ideal public
scheduler. Each first-fault certificate consists of actual cursor steps. -/
set_option autoImplicit false
namespace LEE.V041.IdealReplay.Examples
open Component
open WorkStack (Actor Side Token)
open FlatRefinement (side ports localState)
open ReplaySettlement (erase publicSide)
open ReplaySettlement.Threshold (head guest frozen word visit low)

private abbrev attempt (n : Nat) (w : List Token) :=
  endpoint (erase guest) (publicSide (head n)) w

private def observe : WireAttempt.Result side Nat Nat Unit (fun _ => Nat) →
    Except (WireAttempt.Diagnostic Actor Unit) (List FlatRefinement.Event × Nat)
  | .error e => .error e
  | .ok (events,cells) => .ok (events,cells ⟨.visible 13,rfl⟩)

private def lowResult (n : Nat) : EndpointResult :=
  .ok ([(FlatRefinement.toDelivery (.pub visit),n)],
    Function.update (localState true (publicSide (head n))).cells ⟨.visible 13,rfl⟩ (n+1))

local macro "drive_ideal" : tactic => `(tactic|
  (apply (WireAttempt.mem_run_iff ..).mpr
   repeat' first | exact .stop rfl | apply WireAttempt.Run.next rfl))

/-- Both low worlds issue the entire prepared word. Their active public guest observes
different prestates and leaves different successors. At ten its high callback disagrees
with the offered low token at offset one. -/
theorem threshold_first_fault :
    (.ok ([(FlatRefinement.toDelivery (.pub visit),2)],3) ∈ Part.map observe (attempt 2 frozen.word)) ∧
    (.ok ([(FlatRefinement.toDelivery (.pub visit),4)],5) ∈ Part.map observe (attempt 4 frozen.word)) ∧
    (.error ⟨1,.crossMessageMismatch⟩ ∈ attempt 10 frozen.word) := by
  constructor
  · apply (Part.mem_map_iff _).mpr
    refine ⟨lowResult 2,?_,rfl⟩
    drive_ideal
  constructor
  · apply (Part.mem_map_iff _).mpr
    refine ⟨lowResult 4,?_,rfl⟩
    drive_ideal
  · drive_ideal

/-- Mutating close ownership, the offered callback's sender, and the opening's sender
produces three different diagnoses. A bad guest call is diagnosed after its ingress. -/
theorem mutated_words :
    (.error ⟨2,.boundaryMismatch⟩ ∈ attempt 2 [.toPublic visit,.toPrivate low,.endPublic,.endPrivate]) ∧
    (.error ⟨1,.crossMessageMismatch⟩ ∈ attempt 2
      [.toPublic visit,.toPrivate {low with sender := some (.visible 99)},.endPrivate,.endPublic]) ∧
    (.error ⟨0,.missingSender⟩ ∈ attempt 2 [.toPublic {visit with sender := none}]) ∧
    (.error ⟨1,.handler (.visible 13) ()⟩ ∈ attempt 2 [.toPublic {visit with message := 99}]) := by
  refine ⟨?_,?_,?_,?_⟩ <;> drive_ideal

open ReplaySettlement (PreparedAttempt erase publicSide idOf)
open ReplaySettlement.Threshold (head guest frozen envelope)
open ReplaySettlement.FeeAgreement (assessedMain schema journal assessed_of_error)
open Component.SettlementOutput (select mem_select_iff)
open Component.PreparedFee (Cause eligible)

/-- The high endpoint actually issued the wrong callback on this frozen low
word. Its independent error drives the ideal selector. The charged/external
classification keeps exactly the signer and the original two cell tables. -/
theorem threshold_external_selection :
    let before : schema.Store := (frozen.initial.state,(head 10).accounts)
    let expected : Component.SettlementOutput.Delta schema :=
      {signers := [(21,8)],cells := before, output := {}}
    select (envelope.admission.map Cause.gate) eligible .external (journal envelope)
      (assessedMain idOf guest (head 10) frozen envelope) before =
      Part.some (.reverted (.execution (.crossMessageMismatch 1)) expected) := by
  dsimp only
  apply Part.eq_some_iff.mpr
  have observed : PreparedAttempt guest (head 10) frozen (.error (.crossMessageMismatch 1)) :=
    Part.mem_map (IdealReplay.observe (publicSide (head 10)).inputs) threshold_first_fault.2.2
  exact (mem_select_iff (s := schema)).mpr (.external rfl
    (assessed_of_error ReplaySettlement.Threshold.prepared_at_two.1 observed) rfl rfl)

/-- The synthetic senderless offer fails before entering a guest and cannot be
produced by any successful private run, regardless of handler or predictions. -/
theorem unnamed_word_never_prepared (priv : WorkStack.Handler) (receiver message : Nat)
    (s : Side) (groups : Tagged.Groups) (final : Side) :
    let malformed := [Token.toPublic {visit with sender := none}]
    .error .missingSender ∈ Tagged.publicRun (erase guest) (publicSide (head 10)) malformed ∧
    .ok (malformed,final) ∉ Tagged.privateRun priv receiver message s groups := by
  have raw : .error .missingSender ∈ Tagged.publicRun (erase guest) (publicSide (head 10))
      [.toPublic {visit with sender := none}] := Tagged.public_iff_fuel.mpr ⟨3,rfl⟩
  exact ⟨raw,ReplaySettlement.uncharged_word_unpreparable raw rfl priv receiver message s groups final⟩

end LEE.V041.IdealReplay.Examples
