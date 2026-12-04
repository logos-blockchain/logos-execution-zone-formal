import Idealization

/-! # Fuel in the executable whole-family oracle

Every successful activation pushes one frame. Each frame must be popped before
the final completion check. These statements concern interpreter steps.
-/
set_option autoImplicit false
namespace LEE.Ideal

variable {A I O E S C L V : Type}

/-- Additional fuel preserves a finished, rejected or blocked result. -/
theorem execute_add_fuel (step : C → Step E L C) (observe : C → V) (extra : Nat)
    {fuel : Nat} {q : C} (ready : execute step observe fuel q ≠ .exhausted) :
    execute step observe (fuel + extra) q = execute step observe fuel q := by
  induction fuel generalizing q with
  | zero => exact (ready rfl).elim
  | succ fuel ih =>
    rw [Nat.succ_add]
    simp only [execute] at ready ⊢
    cases next : step q with
    | done | blocked | reject => rfl
    | move l u =>
      rw [next] at ready
      change (execute step observe fuel u).prepend l ≠ .exhausted at ready
      have tail : execute step observe fuel u ≠ .exhausted := fun ex => ready (by rw [ex]; rfl)
      simp [ih tail]

private theorem wholeStep_ne_blocked [DecidableEq A] (h : Handlers A I O E S) (q : Whole A I S) :
    wholeStep h q ≠ .blocked := by
  obtain ⟨frames, cells⟩ := q
  cases frames with
  | nil => simp [wholeStep]
  | cons fr rest =>
    cases fr with
    | mk a jobs =>
      cases jobs with
      | nil => simp [wholeStep]
      | cons d ds => cases eq : h d.target (cells d.target) d.input <;> simp [wholeStep, eq]

/-- A whole family has no external peer on which to block. -/
theorem whole_execute_ne_blocked [DecidableEq A] (h : Handlers A I O E S)
    (fuel : Nat) (q : Whole A I S) : execute (wholeStep h) Whole.cells fuel q ≠ .blocked := by
  induction fuel generalizing q with
  | zero => simp [execute]
  | succ fuel ih =>
    simp only [execute]
    cases step : wholeStep h q with
    | done | reject => simp
    | blocked => exact (wholeStep_ne_blocked h q step).elim
    | move l u =>
      have tail := ih u
      cases next : execute (wholeStep h) Whole.cells fuel u <;> simp_all [Outcome.prepend]

private theorem prepend_finished {out : Outcome E L V} {l : L} {ls : List L} {v : V}
    (done : out.prepend l = .finished ls v) :
    ∃ tail, out = .finished tail v ∧ ls = l :: tail := by
  cases out with
  | finished ticks w =>
    obtain ⟨rfl, rfl⟩ := Outcome.finished.inj done
    exact ⟨_, rfl, rfl⟩
  | exhausted | blocked | rejected => contradiction

/-- From any frame stack, the least successful amount of fuel is twice the
remaining number of activations, plus the initial frame count and the done check. -/
theorem finished_fuel [DecidableEq A] (h : Handlers A I O E S)
    {fuel : Nat} {frames : List (Frame A I)} {c final : A → S}
    {ticks : List (Option (Activation A I O))}
    (done : execute (wholeStep h) Whole.cells fuel ⟨frames, c⟩ = .finished ticks final) :
    let needed := 2 * (ticks.filterMap id).length + frames.length + 1
    needed ≤ fuel ∧
      execute (wholeStep h) Whole.cells needed ⟨frames, c⟩ = .finished ticks final := by
  induction fuel generalizing frames c ticks with
  | zero => contradiction
  | succ n ih =>
    cases frames with
    | nil =>
      change Outcome.finished [] c = _ at done
      obtain ⟨rfl, rfl⟩ := Outcome.finished.inj done
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), rfl⟩
    | cons fr rest =>
      obtain ⟨a, jobs⟩ := fr
      cases jobs with
      | nil =>
        obtain ⟨later, tail, rfl⟩ := prepend_finished (l := none) done
        obtain ⟨bound, enough⟩ := ih tail
        simp only [List.filterMap_cons, id_eq, List.length_cons]
        constructor
        · omega
        · rw [show 2 * (later.filterMap id).length + (rest.length + 1) + 1 =
                (2 * (later.filterMap id).length + rest.length + 1) + 1 by omega]
          exact congrArg (Outcome.prepend none) enough
      | cons d ds =>
        cases act : h d.target (c d.target) d.input with
        | error e => simp [execute, wholeStep, act] at done
        | ok rs =>
          obtain ⟨r, s⟩ := rs
          let next : List (Frame A I) := ⟨d.target, r.children⟩ :: ⟨a, ds⟩ :: rest
          let c' : A → S := fun i => if i = d.target then s else c i
          have more : (execute (wholeStep h) Whole.cells n ⟨next, c'⟩).prepend
              (some (d, r.observation)) = .finished ticks final := by
            simpa [execute, wholeStep, act, next, c'] using done
          obtain ⟨later, tail, rfl⟩ := prepend_finished more
          obtain ⟨bound, enough⟩ := ih tail
          simp only [List.filterMap_cons, id_eq, List.length_cons]
          have lengths : next.length = rest.length + 2 := rfl
          have cost : 2 * ((later.filterMap id).length + 1) + (rest.length + 1) + 1 =
              (2 * (later.filterMap id).length + next.length + 1) + 1 := by omega
          rw [cost]
          refine ⟨Nat.succ_le_succ bound, ?_⟩
          rw [execute]
          simp only [wholeStep, act]
          exact congrArg (Outcome.prepend (some (d, r.observation))) enough

/-- All bounds at or above the least successful fuel reproduce the same labels
and cells, including the interpreter's silent frame returns. -/
theorem finished_at_iff [DecidableEq A] (h : Handlers A I O E S)
    {n : Nat} {frames : List (Frame A I)} {c final : A → S}
    {ticks : List (Option (Activation A I O))}
    (done : execute (wholeStep h) Whole.cells n ⟨frames, c⟩ = .finished ticks final) (fuel : Nat) :
    execute (wholeStep h) Whole.cells fuel ⟨frames, c⟩ = .finished ticks final ↔
      2 * (ticks.filterMap id).length + frames.length + 1 ≤ fuel := by
  constructor
  · exact fun run => (finished_fuel h run).1
  · intro bound
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le bound
    have exactFuel := (finished_fuel h done).2
    have ready := (ne_of_eq_of_ne exactFuel (by simp : Outcome.finished ticks final ≠ .exhausted))
    exact (execute_add_fuel _ _ extra ready).trans exactFuel

end LEE.Ideal
