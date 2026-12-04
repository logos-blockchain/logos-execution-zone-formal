import IdealPending

/-! # Observations of the executable whole-frame oracle

Flatten the frames by reading each frame's pending deliveries in stack order.
The flat graph returns successful activations and final cells, or the handler's
rejection reason. The executable oracle additionally spends fuel on silent frame
closes and on discovering completion.
-/
set_option autoImplicit false
namespace LEE.Ideal

variable {E X V A I O S : Type}

def prefixActivation (x : X) : Except E (List X × V) → Except E (List X × V)
  | .error e => .error e
  | .ok (xs, value) => .ok (x :: xs, value)

/-- Extract a finite outcome, removing silent ticks. An exhausted or blocked
execution has no successful value and no handler rejection to report. -/
def observeOutcome : Outcome E (Option X) V → Option (Except E (List X × V))
  | .finished labels value => some (.ok (labels.filterMap id, value))
  | .rejected e => some (.error e)
  | .exhausted | .blocked => none

@[simp] private theorem observe_silent (out : Outcome E (Option X) V) :
    observeOutcome (out.prepend none) = observeOutcome out := by cases out <;> rfl

@[simp] private theorem observe_event (x : X) (out : Outcome E (Option X) V) :
    observeOutcome (out.prepend (some x)) = (observeOutcome out).map (prefixActivation x) := by
  cases out <;> rfl

variable [DecidableEq A]

inductive FlatRun (h : Handlers A I O E S) :
    List (Delivery A I) → (A → S) → Except E (List (Activation A I O) × (A → S)) → Prop where
  | nil {cells} : FlatRun h [] cells (.ok ([],cells))
  | reject {d ds cells e} : h d.target (cells d.target) d.input = .error e →
      FlatRun h (d :: ds) cells (.error e)
  | cons {d ds cells r s out} :
      h d.target (cells d.target) d.input = .ok (r,s) →
      FlatRun h (r.children ++ ds) (fun a => if a = d.target then s else cells a) out →
      FlatRun h (d :: ds) cells (prefixActivation (d,r.observation) out)

private theorem FlatRun.to_pending {h : Handlers A I O E S} {jobs cells out}
    (run : FlatRun h jobs cells out) : ∀ {obs final}, out = .ok (obs,final) →
      PendingRun h jobs cells obs final := by
  induction run with
  | nil => intro obs final eq; cases eq; exact .nil
  | reject => intro _ _ eq; contradiction
  | @cons d ds cells r s out fired _ ih =>
    intro obs final eq
    cases out with
    | error => contradiction
    | ok pair =>
      obtain ⟨later,after⟩ := pair
      cases eq
      exact .cons fired (ih rfl)

theorem flat_ok_iff_pending {h : Handlers A I O E S} {jobs cells obs final} :
    FlatRun h jobs cells (.ok (obs,final)) ↔ PendingRun h jobs cells obs final := by
  refine ⟨fun run => run.to_pending rfl, ?_⟩
  intro run
  induction run with
  | nil => exact .nil
  | cons fired _ ih => exact .cons fired ih

private def Realizes (h : Handlers A I O E S) (frames : List (Frame A I)) (cells : A → S)
    (out : Except E (List (Activation A I O) × (A → S))) :=
  ∃ fuel, observeOutcome (execute (wholeStep h) Whole.cells fuel ⟨frames,cells⟩) = some out

/-- Eliminate any number of leading empty frames before inspecting the next delivery.
Each skipped frame costs precisely one silent tick of the unmodified oracle. -/
private theorem skip_empty {h : Handlers A I O E S} {jobs cells out}
    (stop : jobs = [] → Realizes h [] cells out)
    (head : ∀ a d ds tail, jobs = d :: (ds ++ tail.flatMap Frame.pending) →
      Realizes h (⟨a,d :: ds⟩ :: tail) cells out) :
    ∀ frames, jobs = frames.flatMap Frame.pending → Realizes h frames cells out := by
  intro frames
  induction frames with
  | nil => exact stop
  | cons frame tail ih =>
    obtain ⟨owner,pending⟩ := frame
    cases pending with
    | nil =>
      intro shape
      obtain ⟨fuel, accepted⟩ := ih shape
      exact ⟨fuel + 1, by simpa [execute, wholeStep] using accepted⟩
    | cons d ds => exact head owner d ds tail

private theorem FlatRun.realize {h : Handlers A I O E S} {jobs cells out}
    (run : FlatRun h jobs cells out) :
    ∀ frames, jobs = frames.flatMap Frame.pending → Realizes h frames cells out := by
  induction run with
  | nil =>
    apply skip_empty
    · intro _; exact ⟨1, rfl⟩
    · intro _ _ _ _ eq; contradiction
  | reject fired =>
    apply skip_empty
    · intro eq; contradiction
    · intro owner d ds tail eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨1, by simp [execute, wholeStep, fired, observeOutcome]⟩
  | @cons d ds cells r s out fired _ ih =>
    apply skip_empty
    · intro eq; contradiction
    · intro owner next rest tail eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      obtain ⟨fuel, accepted⟩ := ih (⟨d.target,r.children⟩ :: ⟨owner,rest⟩ :: tail)
        (by simp [List.append_assoc])
      exact ⟨fuel + 1, by simp [execute, wholeStep, fired, accepted]⟩

private theorem of_execute {h : Handlers A I O E S} (fuel : Nat)
    (frames : List (Frame A I)) (cells : A → S) (out)
    (accepted : observeOutcome (execute (wholeStep h) Whole.cells fuel ⟨frames,cells⟩) = some out) :
    FlatRun h (frames.flatMap Frame.pending) cells out := by
  induction fuel generalizing frames cells out with
  | zero => contradiction
  | succ n ih =>
    cases frames with
    | nil => cases accepted; exact .nil
    | cons frame tail =>
      obtain ⟨owner,pending⟩ := frame
      cases pending with
      | nil =>
        simp only [execute, wholeStep, observe_silent] at accepted
        exact ih tail cells out accepted
      | cons d ds =>
        cases fired : h d.target (cells d.target) d.input with
        | error e =>
          simp [execute, wholeStep, fired, observeOutcome] at accepted
          subst out
          exact .reject fired
        | ok pair =>
          obtain ⟨r,s⟩ := pair
          simp only [execute, wholeStep, fired, observe_event, Option.map_eq_some_iff] at accepted
          obtain ⟨rest, after, rfl⟩ := accepted
          exact .cons fired (by simpa [List.append_assoc] using ih _ _ rest after)

/-- Arbitrary frames, exact committed observations and defined rejections. The fuel
witness includes the empty-frame closes and the oracle's final completion check. -/
theorem flat_iff_execute {h : Handlers A I O E S} {frames : List (Frame A I)} {cells out} :
    FlatRun h (frames.flatMap Frame.pending) cells out ↔
      ∃ fuel, observeOutcome (execute (wholeStep h) Whole.cells fuel ⟨frames,cells⟩) = some out :=
  ⟨fun run => run.realize frames rfl, fun ⟨fuel,accepted⟩ => of_execute fuel frames cells out accepted⟩

end LEE.Ideal
