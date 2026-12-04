import FlatSplitAgreement
import ComponentLocality

/-! # Replaying a prepared tagged word on a changed public head

Only receivers in the newly appended public input log need the same initial
cell. Prior log entries may describe other transactions and impose no condition.
-/
set_option autoImplicit false
namespace LEE.V041.FlatSplit
open WorkStack (Actor Call Side)
open FlatRefinement (Event sideLog)
open Component.Locality (activated frame)

private def receivers (entries : List (Call × Nat)) := entries.map fun e => e.1.receiver

private theorem visible_activated (events : List Event) (n : Nat) :
    Actor.visible n ∈ activated events ↔ n ∈ receivers (sideLog true events) := by
  induction events with
  | nil => simp [activated, receivers, sideLog]
  | cons e rest ih =>
    obtain ⟨⟨sender,target,msg⟩,obs⟩ := e
    cases target <;>
      simp [activated, receivers, sideLog, FlatRefinement.side, Refinement.publicSide,
        FlatRefinement.logEntry, FlatRefinement.toCall, FlatRefinement.number, Refinement.number]
        at ih ⊢ <;> first | exact ih | exact or_congr Iff.rfl ih

/-- The live successor stages the preview's final values on receivers in its
appended log, preserves other live cells, and appends that log to the live log. -/
def replayResult (old final live : Side) : Side :=
  let appended := final.inputs.drop old.inputs.length
  ⟨fun n => if n ∈ receivers appended then final.state n else live.state n,
   live.inputs ++ appended⟩

/-- A successful preview supplies both the prepared word and its actual public
footprint. Agreement on those public receiver cells suffices for raw public
replay and a whole execution retaining the private result and prediction rows. -/
theorem replay_of_unchanged_footprint {h receiver message s old groups w u final}
    (preview : FlatWorkStack.Accepted h receiver message s old groups w u final)
    (live : Side)
    (agree : ∀ entry ∈ final.inputs.drop old.inputs.length,
      old.state entry.1.receiver = live.state entry.1.receiver) :
    Replay h live w (replayResult old final live) ∧
      FlatWorkStack.Accepted h receiver message s live groups w u (replayResult old final live) := by
  obtain ⟨events,run,privLog,pubLog⟩ := FlatRefinement.some_groups_iff_component.mp ⟨groups,preview⟩
  have suffix : final.inputs.drop old.inputs.length = sideLog true events := by simp [pubLog]
  have changed : ∀ a ∈ activated events, Refinement.cells s old a = Refinement.cells s live a := by
    intro a visited
    cases a with
    | hidden => rfl
    | visible n =>
      obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp ((visible_activated events n).mp visited)
      exact agree entry (suffix ▸ mem)
  have replayed := Component.Locality.replay run (Refinement.cells s live) changed
  have same : frame (activated events) (Refinement.cells u final) (Refinement.cells s live) =
      Refinement.cells u (replayResult old final live) := by
    funext a
    cases a with
    | hidden n =>
      by_cases visited : Actor.hidden n ∈ activated events
      · simp [frame,visited,Refinement.cells]
      · simpa [frame,visited,Refinement.cells] using (Component.Locality.untouched run visited).symm
    | visible n =>
      simp only [frame, Refinement.cells, replayResult, suffix, visible_activated]
  rw [same] at replayed
  obtain ⟨actual,newRun⟩ := FlatRefinement.some_groups_iff_component.mpr
    ⟨events,replayed,privLog,by simp [replayResult,suffix]⟩
  have publicRun := (private_root_mode_agreement.mp newRun).2
  exact ⟨publicRun,(prepared_word_across_heads (private_root_mode_agreement.mp preview).1 live _).mp publicRun⟩

end LEE.V041.FlatSplit
