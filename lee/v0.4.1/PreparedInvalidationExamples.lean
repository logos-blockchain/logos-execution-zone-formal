import PreparedInvalidation
import ReplaySettlementThreshold

/-! Compute the exact invalidation condition for the prepared low-threshold word on
every public state, including arbitrary adjacent actors and prior observation logs. -/
set_option autoImplicit false
namespace LEE.V041.PreparedInvalidation.Examples
open WorkStack (Actor Call Side)
open ReplaySettlement (erase publicSide)
open ReplaySettlement.Threshold (guest frozen visit low prepared_at_two head)

private def successor (s : Side) : Side :=
  ⟨fun a => if a = 13 then s.state 13 + 1 else s.state a,s.inputs ++ [(visit,s.state 13)]⟩

private def high : Call := {low with message := 3}

private theorem dispatched (s : Side) :
    WorkStack.dispatch (erase guest) .visible visit s = some (successor s,
      [.priv (if s.state 13 < 10 then low else high)]) := by
  by_cases below : s.state 13 < 10 <;>
    simp [WorkStack.dispatch,guest,visit,erase,successor,WorkStack.enqueue,low,high,below]

private theorem below_run {s : Side} (below : s.state 13 < 10) :
    .ok (successor s) ∈ Tagged.publicRun (erase guest) s frozen.word := by
  have fired := dispatched s
  rw [if_pos below] at fired
  rw [IdealReplay.public_eq_control]
  apply Tagged.mem_eval_iff.mpr
  refine .next (q' := ⟨.active (.job (.pub visit) (.close .root)),s,1⟩) rfl ?_
  refine .next (q' := ⟨.active (.job (.priv low) (.close .root)),successor s,1⟩) ?_ ?_
  · simp [IdealReplay.controlStep,fired]
  repeat' first | exact .stop rfl | refine .next rfl ?_

private theorem high_run {s : Side} (above : 10 ≤ s.state 13) :
    .error (.crossMessageMismatch 1) ∈ Tagged.publicRun (erase guest) s frozen.word := by
  have fired := dispatched s
  rw [if_neg (Nat.not_lt.mpr above)] at fired
  rw [IdealReplay.public_eq_control]
  apply Tagged.mem_eval_iff.mpr
  refine .next (q' := ⟨.active (.job (.pub visit) (.close .root)),s,1⟩) rfl ?_
  refine .next (q' := ⟨.active (.job (.priv high) (.close .root)),successor s,1⟩) ?_ ?_
  · simp [IdealReplay.controlStep,fired]
  exact .stop rfl

/-- The entire region is the strict threshold at one receiver. A success
postcondition may inspect the exact successor and its appended receiver prestate. -/
theorem threshold_region (s : Side) (post : Side → Prop) :
    accepts (erase guest) frozen.word s post ↔ s.state 13 < 10 ∧ post (successor s) := by
  rw [← success_iff prepared_at_two.1]
  constructor
  · rintro ⟨pub,run,goal⟩
    by_cases below : s.state 13 < 10
    · cases Except.ok.inj (Part.mem_unique run (below_run below))
      exact ⟨below,goal⟩
    · cases Part.mem_unique run (high_run (Nat.le_of_not_lt below))
  · rintro ⟨below,goal⟩; exact ⟨_,below_run below,goal⟩

theorem threshold_first_fault (s : Side) (err : Tagged.Error) :
    firstFault (erase guest) s frozen.word err ↔ 10 ≤ s.state 13 ∧ err = .crossMessageMismatch 1 := by
  rw [← failure_iff prepared_at_two.1]
  constructor
  · intro bad
    by_cases below : s.state 13 < 10
    · cases Part.mem_unique bad (below_run below)
    · exact ⟨Nat.le_of_not_lt below,Except.error.inj (Part.mem_unique bad (high_run (Nat.le_of_not_lt below)))⟩
  · rintro ⟨above,rfl⟩; exact high_run above

/-- Public data at a genuinely visited receiver may change while the prepared outcome
class is preserved. States on opposite sides invalidate the same word. -/
theorem threshold_same_class (old live : Side) :
    (∃ c, classified (erase guest) old frozen.word c ∧ classified (erase guest) live frozen.word c) ↔
      (old.state 13 < 10 ↔ live.state 13 < 10) := by
  have total (s : Side) : ¬ continues (erase guest) s frozen.word := by
    intro inf
    have empty := (divergence_iff prepared_at_two.1 _).mpr inf
    by_cases below : s.state 13 < 10
    · have ok := below_run below; rw [empty] at ok; exact Part.not_mem_none _ ok
    · have bad := high_run (Nat.le_of_not_lt below); rw [empty] at bad; exact Part.not_mem_none _ bad
  rw [same_class_iff prepared_at_two.1]
  simp only [threshold_region,threshold_first_fault,total,and_true,and_false,or_false]
  constructor
  · rintro (⟨lo,hi⟩ | ⟨_,⟨lo,_⟩,hi,_⟩) <;> omega
  · intro eq
    by_cases below : old.state 13 < 10
    · exact .inl ⟨below,eq.mp below⟩
    · exact .inr ⟨.crossMessageMismatch 1,⟨by omega,rfl⟩,by omega,rfl⟩

/-- The visited address really changes its initial data. The two low runs accept the
same prepared word, yet return different logs and public states. At ten that same
word cannot succeed at all and has an indexed first-fault certificate. -/
theorem touched_is_strict :
    let s := publicSide (head 2)
    let t := publicSide (head 4)
    let u := publicSide (head 10)
    (visit,2) ∈ (successor s).inputs ∧ s.state visit.receiver ≠ t.state visit.receiver ∧
    accepts (erase guest) frozen.word s (fun pub => pub.inputs = [(visit,2)] ∧ pub.state 13 = 3) ∧
    accepts (erase guest) frozen.word t (fun pub => pub.inputs = [(visit,4)] ∧ pub.state 13 = 5) ∧
    ¬ accepts (erase guest) frozen.word u (fun _ => True) ∧
    firstFault (erase guest) u frozen.word (.crossMessageMismatch 1) := by
  dsimp only
  rw [threshold_region,threshold_region,threshold_region,threshold_first_fault]
  decide

end LEE.V041.PreparedInvalidation.Examples
