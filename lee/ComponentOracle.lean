import ComponentOracleAdapter
import OracleFuel

/-! # Adequacy of the executable oracle for closed partial components

A root and a dependent store determine the ordinary frame interpreter. It may
be run with any fuel. Handler rejections are defined outcomes. For successful
runs the observer removes only the silent frame returns.
-/
set_option autoImplicit false
namespace LEE.Component.Oracle

variable {A M O E : Type} {S : A → Type} [DecidableEq A]

/-- Run the existing executable oracle with the stamped root and tagged actor cells. -/
def runAt (h : Handlers A M O E S) (c : Whole.Cells S) (root : Request A M) (fuel : Nat) :=
  Ideal.execute (Ideal.wholeStep (handlers h)) Ideal.Whole.cells fuel
    (Ideal.start (delivery (stamp none root)) (cells c))

private theorem flat_iff_runAt (h : Handlers A M O E S) (c : Whole.Cells S) (root : Request A M) (y) :
    Ideal.FlatRun (handlers h) [delivery (stamp none root)] (cells c) y ↔
      ∃ fuel, Ideal.observeOutcome (runAt h c root fuel) = some y := by
  let fr : Ideal.Frame A (Option A × M) := ⟨root.target, [delivery (stamp none root)]⟩
  exact Ideal.flat_iff_execute (frames := [fr])

/-- A specified component outcome occurs exactly when the executable oracle
reports its faithful encoding at some finite bound. -/
theorem mem_close_iff_execute (h : Handlers A M O E S) (c : Whole.Cells S) (root : Request A M) (x) :
    x ∈ close h c root ↔ ∃ fuel, Ideal.observeOutcome (runAt h c root fuel) = some (encodeResult x) :=
  (mem_close_iff_flat h c root x).trans (flat_iff_runAt h c root _)

/-- Every defined oracle result comes from a closed component outcome. -/
theorem execute_iff_close (h : Handlers A M O E S) (c : Whole.Cells S) (root : Request A M) (y) :
    (∃ fuel, Ideal.observeOutcome (runAt h c root fuel) = some y) ↔
      ∃ x, x ∈ close h c root ∧ encodeResult x = y :=
  (flat_iff_runAt h c root y).symm.trans (flat_iff_close h c root y)

/-- The original successful pending-list graph recovers the full activation
sequence, including senders, and the precisely tagged final cell of each actor. -/
theorem close_ok_iff_pending (h : Handlers A M O E S) (c final : Whole.Cells S)
    (root : Request A M) (events : List (Delivery A M × O)) :
    .ok (events, final) ∈ close h c root ↔
      Ideal.PendingRun (handlers h) [delivery (stamp none root)] (cells c)
        (events.map encodeActivation) (cells final) :=
  (mem_close_iff_flat h c root _).trans Ideal.flat_ok_iff_pending

theorem close_error_iff_rejected (h : Handlers A M O E S) (c : Whole.Cells S)
    (root : Request A M) (e : Failure E) :
    .error e ∈ close h c root ↔ ∃ fuel, runAt h c root fuel = .rejected e := by
  rw [mem_close_iff_execute]
  apply exists_congr
  intro fuel
  cases runAt h c root fuel <;> simp [Ideal.observeOutcome, encodeResult]

/-- The whole oracle never blocks. Exhaustion at every finite bound is therefore
equivalent to absence of any result, including rejection, in the partial model. -/
theorem close_undefined_iff_all_exhausted (h : Handlers A M O E S) (c : Whole.Cells S)
    (root : Request A M) :
    close h c root = Part.none ↔ ∀ fuel, runAt h c root fuel = .exhausted := by
  rw [Part.eq_none_iff]
  constructor
  · intro absent fuel
    have noValue : Ideal.observeOutcome (runAt h c root fuel) = none := by
      cases seen : Ideal.observeOutcome (runAt h c root fuel) with
      | none => rfl
      | some y =>
        obtain ⟨x, present, _⟩ := (execute_iff_close h c root y).mp ⟨fuel, seen⟩
        exact (absent x present).elim
    have unblocked : runAt h c root fuel ≠ .blocked := Ideal.whole_execute_ne_blocked _ _ _
    cases run : runAt h c root fuel with
    | exhausted => rfl
    | blocked => exact (unblocked run).elim
    | rejected | finished => simp [run, Ideal.observeOutcome] at noValue
  · intro exhausted x present
    obtain ⟨fuel, reported⟩ := (mem_close_iff_execute h c root x).mp present
    rw [exhausted fuel] at reported
    contradiction

private theorem observe_ok_iff {X F V : Type} {out : Ideal.Outcome F (Option X) V} {xs : List X} {v : V} :
    Ideal.observeOutcome out = some (.ok (xs, v)) ↔
      ∃ ticks, out = .finished ticks v ∧ ticks.filterMap id = xs := by
  cases out <;> simp [Ideal.observeOutcome, and_comm]

/-- For a candidate successful trace of length k the oracle needs exactly
2k + 2 units of fuel from the root. Any greater fuel produces the same result. -/
theorem success_at_fuel_iff (h : Handlers A M O E S) (c final : Whole.Cells S)
    (root : Request A M) (events : List (Delivery A M × O)) (fuel : Nat) :
    Ideal.observeOutcome (runAt h c root fuel) = some (encodeResult (.ok (events, final))) ↔
      .ok (events, final) ∈ close h c root ∧ 2 * events.length + 2 ≤ fuel := by
  let frames := (Ideal.start (delivery (stamp none root)) (cells c)).frames
  have threshold {ticks : List (Option (Ideal.Activation A (Option A × M) O))}
      (seen : ticks.filterMap id = events.map encodeActivation) :
      2 * (ticks.filterMap id).length + frames.length + 1 = 2 * events.length + 2 := by
    simp [seen, frames, Ideal.start, Nat.add_assoc]
  constructor
  · intro result
    obtain ⟨ticks, run, seen⟩ := observe_ok_iff.mp result
    have enough := (Ideal.finished_fuel (handlers h) (frames := frames) run).1
    exact ⟨(mem_close_iff_execute h c root _).mpr ⟨fuel, result⟩, threshold seen ▸ enough⟩
  · rintro ⟨defined, enough⟩
    obtain ⟨n, outcome⟩ := (mem_close_iff_execute h c root _).mp defined
    obtain ⟨ticks, run, seen⟩ := observe_ok_iff.mp outcome
    apply observe_ok_iff.mpr
    exact ⟨ticks, (Ideal.finished_at_iff (handlers h) (frames := frames) run fuel).mpr
      ((threshold seen).symm ▸ enough), seen⟩

end LEE.Component.Oracle
