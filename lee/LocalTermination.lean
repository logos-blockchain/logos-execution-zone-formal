import IdealPending

/-! # Total actor steps can generate a divergent local burst

A one-actor family has no peer, no error value and one possible delivery.
Every activation returns immediately and sends precisely that delivery to itself.
This isolates the domain question for an operation that runs until a side yields.
-/
set_option autoImplicit false
namespace LEE.Ideal.LocalTermination

def root : Delivery Unit Unit := ⟨(), ()⟩

def loop : Handlers Unit Unit Unit Empty Unit := fun _ s _ => .ok (⟨(), [root]⟩, s)

private theorem empty_of_completion {jobs initial obs final}
    (run : PendingRun loop jobs initial obs final) : jobs = [] := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    simp [loop] at step
    obtain ⟨rfl, rfl⟩ := step
    simp at ih

theorem no_local_completion (initial final : Unit → Unit) (obs : List (Activation Unit Unit Unit)) :
    ¬ PendingRun loop [root] initial obs final := fun run => by
  cases empty_of_completion run

/-- Specialize the proposed total Open to a closed family. Even soundness on
successful answers is impossible here: Empty provides no rejection to return. -/
theorem no_total_saturation
    (component : (Unit → Unit) → Unit →
      Except Empty (List (Activation Unit Unit Unit) × (Unit → Unit))) :
    ¬ (∀ initial obs final, component initial () = .ok (obs, final) →
      PendingRun loop [root] initial obs final) := by
  intro sound
  let initial : Unit → Unit := fun _ => ()
  cases h : component initial () with
  | error e => cases e
  | ok p => exact no_local_completion initial p.2 p.1 (sound initial p.1 p.2 h)

end LEE.Ideal.LocalTermination
