import ComponentWireAttempt
import ComponentExamples

/-! Re-entry, rejection priority, exact offsets and an infinitely recursive
public handler, all on the single ideal public endpoint. -/
set_option autoImplicit false
namespace LEE.Component.WireAttempt.Examples

open LEE.Component.Examples.Callback

private def publicHandlers : SideHandlers side true Message Nat Unit Cell := fun a => handler a.val
private def attempt := run side publicHandlers (initial true).cells

local macro "checkAttempt" : tactic => `(tactic|
  (apply (mem_run_iff ..).mpr
   repeat' first | exact Run.stop rfl | apply Run.next rfl))

/-- While the first private callback is outstanding the same public endpoint
accepts a second public activation, then resumes the saved sibling. -/
theorem reentry :
    ∃ cells, .ok ([(visit,3),(nested,9)],cells) ∈ attempt expected.wire ∧
      cells ⟨.v,rfl⟩ = 4 := by
  let cells := Function.update (Function.update (initial true).cells ⟨.v,rfl⟩ 4) ⟨.v2,rfl⟩ ()
  exact ⟨cells,by checkAttempt,rfl⟩

/-- A live callback expects c1. A correctly directed call promising c2 fails
at one, before the corrupt suffix could be examined. -/
theorem first_discrepancy (suffix : Word Actor Message) :
    .error ⟨1,.crossMessageMismatch⟩ ∈ attempt ((false,.call visit) :: (true,.call second) :: suffix) := by
  checkAttempt

/-- The first two tokens match. The third is legitimate re-entry but refuses
inside the nested public actor, with all three wire tokens already consumed. -/
theorem nested_refusal (suffix : Word Actor Message) :
    .error ⟨3,.handler .v2 ()⟩ ∈ attempt
      ((false,.call visit) :: (true,.call first) :: (false,.call {nested with message := .c2}) :: suffix) := by
  checkAttempt

theorem missing_and_forged (suffix : Word Actor Message) :
    .error ⟨0,.missingSender⟩ ∈ attempt ((false,.call {visit with sender := none}) :: suffix) ∧
    .error ⟨0,.invalidOrigin⟩ ∈ attempt ((false,.call {visit with sender := some .v}) :: suffix) := by
  constructor <;> checkAttempt

/-- At the root a stray token is left unread. During an outstanding callback,
end of input prevents its required private return or further re-entry. -/
theorem incomplete_and_suspended :
    .error ⟨0,.incompleteBoundary⟩ ∈ attempt [(false,.returned)] ∧
    .error ⟨2,.boundaryMismatch⟩ ∈ attempt [(false,.call visit),(true,.call first)] := by
  constructor <;> checkAttempt

/-- The older play relation can stop after the outbound callback if the final
stack is unconstrained. This exact two-token word fails the diagnostic attempt. -/
theorem truncated_play :
    ∃ u, Plays true (saturate side true publicHandlers) none (initial true)
      [(false,.call visit),(true,.call first)] [[(visit,3)]] u ∧
      u.stack ≠ [] ∧ .error ⟨2,.boundaryMismatch⟩ ∈ attempt [(false,.call visit),(true,.call first)] := by
  let rest : List (Task Actor Message) := [.awaitReturn,.issue second,.sendReturn]
  let u : State true := ⟨rest,Function.update (initial true).cells ⟨.v,rfl⟩ 4⟩
  refine ⟨u,.receive (.send ?_ .idle),by decide,incomplete_and_suspended.2⟩
  apply (mem_saturate_iff ..).mpr
  let active : State true := ⟨[.issue visit,.sendReturn],(initial true).cells⟩
  let fired : State true := ⟨[.issue first,.issue second,.sendReturn],u.cells⟩
  change LocalRun (localTick side true publicHandlers) active
    (.ok (⟨[(visit,3)],some (.call first)⟩,u))
  have activation : localTick side true publicHandlers active = .next (some (visit,3)) fired := rfl
  have emit : localTick side true publicHandlers fired = .yield (.call first) u := rfl
  exact LocalRun.next activation (.yield emit)

private abbrev Cells (_ : Bool) := Unit
private def forever : SideHandlers id true Unit Unit Empty Cells :=
  fun _ _ _ => .ok (⟨(),[⟨true,()⟩]⟩,())
private def ingress : Delivery Bool Unit := ⟨some false,true,()⟩

/-- The first ingress really is consumed. Every successive public activation
enqueues one new local delivery, so even a malformed remaining token cannot
produce a boundary failure. -/
theorem self_call_diverges (suffix : Word Bool Unit) :
    run id forever (fun _ => ()) ((false,.call ingress) :: suffix) = Part.none := by
  let startQ := start (O := Unit) (S := Cells) id (fun _ => ()) ((false,.call ingress) :: suffix)
  let activeQ : Cursor id Unit Unit Cells :=
    ⟨.active,⟨[.issue ingress,.sendReturn],fun _ => ()⟩,suffix,1,[]⟩
  have first : step id forever startQ = .inr activeQ := rfl
  change runFrom id forever startQ = Part.none
  unfold runFrom PartialIteration.iterate
  have more : Sum.inr activeQ ∈ Part.some (step id forever startQ) := by simp [first]
  rw [PFun.fix_fwd_eq (f := fun q => Part.some (step id forever q)) more]
  apply undefined_of_invariant id forever (fun q =>
    q.phase = .active ∧ ∃ (d : Delivery Bool Unit) (rest : List (Task Bool Unit)), d.target = true ∧ q.machine.stack = .issue d :: rest)
  · rintro ⟨ph,⟨stack,cells⟩,word,n,events⟩ ⟨rfl,d,rest,home,rfl⟩
    let again : Delivery Bool Unit := ⟨some d.target,true,()⟩
    let v : Cursor id Unit Unit Cells :=
      ⟨.active,⟨.issue again :: rest,Function.update cells ⟨d.target,home⟩ ()⟩,
       word,n,events ++ [(d,())]⟩
    refine ⟨v,?_,rfl,again,rest,rfl,rfl⟩
    have localActor : id d.target = true := home
    simp only [step]
    rw [localTick_issue_home id true forever cells d rest localActor]
    rfl
  · exact ⟨rfl,ingress,[.sendReturn],rfl,rfl⟩

end LEE.Component.WireAttempt.Examples
