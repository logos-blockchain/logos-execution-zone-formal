import Idealization

/-! # Pending deliveries and the whole interpreter

A pending list records the depth-first delivery order without the interpreter's silent
frame closes. This proof interface lets a refinement assemble completed subtrees.
-/

set_option autoImplicit false
namespace LEE.Ideal

variable {A I O E S : Type} [DecidableEq A]

inductive PendingRun (h : Handlers A I O E S) :
    List (Delivery A I) → (A → S) → List (Activation A I O) → (A → S) → Prop where
  | nil {cells} : PendingRun h [] cells [] cells
  | cons {d ds cells r s obs final} :
      h d.target (cells d.target) d.input = .ok (r, s) →
      PendingRun h (r.children ++ ds) (fun a => if a = d.target then s else cells a) obs final →
      PendingRun h (d :: ds) cells ((d, r.observation) :: obs) final

theorem PendingRun.append {h : Handlers A I O E S} {jobs rest : List (Delivery A I)}
    {initial mid final : A → S} {left right : List (Activation A I O)}
    (first : PendingRun h jobs initial left mid) (second : PendingRun h rest mid right final) :
    PendingRun h (jobs ++ rest) initial (left ++ right) final := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (by simpa [List.append_assoc] using ih second)

private theorem pending_frames {h : Handlers A I O E S} {frames : List (Frame A I)}
    {initial final : A → S} {obs : List (Activation A I O)}
    (run : PendingRun h (frames.flatMap Frame.pending) initial obs final) :
    ∃ n ticks, execute (wholeStep h) Whole.cells n ⟨frames, initial⟩ = .finished ticks final ∧
      ticks.filterMap id = obs := by
  generalize bound : 2 * obs.length + frames.length = k
  induction k using Nat.strong_induction_on generalizing frames initial obs with
  | h k ih =>
    cases frames with
    | nil =>
      cases run with
      | nil => exact ⟨1, [], rfl, rfl⟩
    | cons f tail =>
      obtain ⟨a, jobs⟩ := f
      cases jobs with
      | nil =>
        have smaller : 2 * obs.length + tail.length < k := by simp at bound; omega
        have onTail : PendingRun h (tail.flatMap Frame.pending) initial obs final := run
        obtain ⟨n, ticks, fin, seen⟩ := ih _ smaller onTail rfl
        exact ⟨n + 1, none :: ticks, by simp [execute, wholeStep, fin, Outcome.prepend], seen⟩
      | cons d ds =>
        simp only [List.flatMap_cons, List.cons_append] at run
        cases run with
        | cons step after =>
          rename_i r s later
          let nextFrames : List (Frame A I) := ⟨d.target, r.children⟩ :: ⟨a, ds⟩ :: tail
          have next : PendingRun h (nextFrames.flatMap Frame.pending)
              (fun i => if i = d.target then s else initial i) later final := by
            simpa [nextFrames, List.append_assoc] using after
          have smaller : 2 * later.length + nextFrames.length < k := by
            simp [nextFrames] at bound ⊢
            omega
          obtain ⟨n, ticks, fin, seen⟩ := ih _ smaller next rfl
          exact ⟨n + 1, some (d, r.observation) :: ticks, by
            simp [execute, wholeStep, step, nextFrames, fin, Outcome.prepend], by simp [seen]⟩

/-- A completed pending-list derivation at the root has a completed whole interpreter run.
The interpreter may take additional silent steps to return through its suspended frames. -/
theorem pending_whole_accepts {h : Handlers A I O E S} {root : Delivery A I}
    {initial final : A → S} {obs : List (Activation A I O)}
    (run : PendingRun h [root] initial obs final) : WholeAccepts h root initial obs final :=
  pending_frames (frames := [⟨root.target, [root]⟩]) run

end LEE.Ideal
