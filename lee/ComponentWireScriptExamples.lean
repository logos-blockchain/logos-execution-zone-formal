import ComponentWireScriptAgreement
import ComponentWireAttemptExamples

/-! Two limits of the uninstrumented interaction result on concrete executions. -/
set_option autoImplicit false
namespace LEE.Component.WireScript.Examples

open LEE.Component.Examples.Callback
open WireAttempt (Word)

private def guest : SideHandlers side true Message Nat Unit Cell := fun a => handler a.val
private def normal := (initial true).cells
private def offered : Word Actor Message :=
  [(false,.call visit),(true,.call first),(false,.call {nested with message := .c2})]

/-- The same program, offered word and root are used twice. On a low public
cell the outer actor refuses; on the normal cell a nested actor refuses later. -/
private def guarded : SideHandlers side true Message Nat Unit Cell := fun a cell d =>
  match a with
  | ⟨.v,_⟩ => if cell = 0 then .error () else handler .v cell d
  | a => handler a.val cell d

private def low := Function.update normal ⟨Actor.v,rfl⟩ 0

private theorem real_fault (cells : SideCells side true Cell) (n : Nat) (a : Actor)
    (atFault : .error ⟨n,.handler a ()⟩ ∈ WireAttempt.run side guarded cells offered) :
    .error (.handler ()) ∈ raw side guarded cells offered root := by
  have tagged := Part.mem_map (mapError diagnosticCause) atFault
  rw [← script_agreement side guarded cells offered root] at tagged
  obtain ⟨answer,rawMem,eq⟩ := (Part.mem_map_iff ..).mp tagged
  cases answer with
  | error e => cases eq; exact rawMem
  | ok p =>
    obtain ⟨tr,s⟩ := p
    change (if (s false).isEmpty && (s true).stack.isEmpty then Except.ok (tr.events,(s true).cells)
      else Except.error (Cause.wire : Cause Unit)) = Except.error (Cause.handler ()) at eq
    split at eq <;> cases eq

private theorem low_fails : .error ⟨1,.handler Actor.v ()⟩ ∈ WireAttempt.run side guarded low offered := by
  apply (WireAttempt.mem_run_iff ..).mpr
  repeat' first | exact WireAttempt.Run.stop rfl | apply WireAttempt.Run.next rfl

private theorem high_fails : .error ⟨3,.handler Actor.v2 ()⟩ ∈ WireAttempt.run side guarded normal offered := by
  apply (WireAttempt.mem_run_iff ..).mpr
  repeat' first | exact WireAttempt.Run.stop rfl | apply WireAttempt.Run.next rfl

theorem indistinguishable_refusals :
    raw side guarded low offered root = raw side guarded normal offered root ∧
      WireAttempt.run side guarded low offered ≠ WireAttempt.run side guarded normal offered := by
  constructor
  · exact (Part.eq_some_iff.mpr (real_fault _ _ _ low_fails)).trans
      (Part.eq_some_iff.mpr (real_fault _ _ _ high_fails)).symm
  · intro same
    have r := low_fails
    rw [same] at r
    cases Part.mem_unique r high_fails

/-- An exhausted script finishes `interact` at its turn even while a public
callback is outstanding. The completion observer rejects that exact raw value. -/
theorem incomplete_raw_success :
    ∃ tr s, .ok (tr,s) ∈ raw side guest normal [(false,.call visit),(true,.call first)] root ∧
      tr.wire = [(false,.call visit),(true,.call first)] ∧
      (s true).stack = [.awaitReturn,.issue second,.sendReturn] ∧
      observe (E := Unit) side (.ok (tr,s)) = .error .wire := by
  let z : LEE.Component.Examples.Callback.State true := ⟨[.awaitReturn,.issue second,.sendReturn],Function.update normal ⟨.v,rfl⟩ 4⟩
  let inp : LEE.Component.Examples.Callback.State true := ⟨[.issue visit,.sendReturn],normal⟩
  let fired : LEE.Component.Examples.Callback.State true := ⟨[.issue first,.issue second,.sendReturn],z.cells⟩
  have one : localTick side true guest inp = .next (some (visit,3)) fired := rfl
  have two : localTick side true guest fired = .yield (.call first) z := rfl
  have burst : .ok (⟨[(visit,3)],some (.call first)⟩,z) ∈
      saturate side true guest ⟨[],normal⟩ (.incoming (.call visit)) :=
    (mem_saturate_iff ..).mpr (.next one (.yield two))
  let state := pair side [] z
  let tr : Transcript (P Actor Message) (X Actor Message Nat) :=
    ⟨[(false,.call visit),(true,.call first)],[(visit,3)]⟩
  refine ⟨tr,state,?_,rfl,rfl,rfl⟩
  rw [raw,mem_interact_iff]
  let s := pair side [(false,.call visit),(true,.call first)] ⟨[],normal⟩
  have x : .ok (⟨[],some (.call visit)⟩,[(true,.call first)]) ∈
      endpoints side guest false (s false) (.start root) := Part.mem_some _
  let s' := putSide s false [(true,.call first)]
  have y : .ok (⟨[(visit,3)],some (.call first)⟩,z) ∈
      endpoints side guest true (s' true) (.incoming (.call visit)) :=
    Part.mem_map (mapError publicCause) burst
  let s'' := putSide s' true z
  have last : .ok (⟨[],none⟩,[]) ∈ endpoints side guest false (s'' false) (.incoming (.call first)) :=
    Part.mem_some _
  have graph := Exchange.emit x (Exchange.emit y (Exchange.finish last))
  simpa [Bool.not,prependTurn,tr,state,s'',s',s] using graph

end LEE.Component.WireScript.Examples
