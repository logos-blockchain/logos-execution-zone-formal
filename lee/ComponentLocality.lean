import ComponentClosed
import Mathlib.Data.Finset.Basic

/-! # Local state and successful synchronous roots

The footprint comes from the stamped deliveries that actually fired in the
original run, including reentry. Replay retains the full fixed-cut transcript.
-/
set_option autoImplicit false
namespace LEE.Component.Locality

variable {A M O E : Type} {S : A → Type} [DecidableEq A]

def activated (events : List (Delivery A M × O)) : Finset A :=
  (events.map (fun e => e.1.target)).toFinset

def frame (actors : Finset A) (inside outside : Whole.Cells S) : Whole.Cells S :=
  fun a => if a ∈ actors then inside a else outside a

private theorem frame_update (actors : Finset A) (c outside : Whole.Cells S) {a : A}
    (visited : a ∈ actors) (v : S a) :
    frame actors (Function.update c a v) outside = Function.update (frame actors c outside) a v := by
  funext x
  by_cases eq : x = a
  · subst x; simp [frame, visited]
  · simp [frame, Function.update_of_ne eq]

private def withFrame (actors : Finset A) (outside : Whole.Cells S) (q : Whole.State A M S) :
    Whole.State A M S := {q with cells := frame actors q.cells outside}

/-- Routing and return steps consult no cell. A successful handler step
consults and changes exactly the target recorded as its activation. -/
private theorem step_frame (side : A → Bool) (h : Handlers A M O E S) (q : Whole.State A M S)
    (actors : Finset A) (outside : Whole.Cells S) :
    match Whole.step side h q with
    | .fail _ => True
    | .done f => Whole.step side h (withFrame actors outside q) = .done (frame actors f outside)
    | .more p n => activated p.events ⊆ actors →
        Whole.step side h (withFrame actors outside q) = .more p (withFrame actors outside n) := by
  obtain ⟨owner, jobs, c⟩ := q
  cases jobs with
  | nil => rfl
  | cons a jobs =>
    cases a with
    | returnToCaller => exact fun _ => rfl
    | issue d =>
      by_cases home : side d.target = owner
      · cases fired : h d.target (c d.target) d with
        | error => simp [Whole.step, home, fired]
        | ok pair =>
          obtain ⟨r,v⟩ := pair
          simp only [Whole.step, home, if_pos, fired]
          intro sub
          have visited : d.target ∈ actors := sub (by simp [activated])
          have atTarget : frame actors c outside d.target = c d.target := if_pos visited
          simp [withFrame, Whole.step, home, atTarget, fired, frame_update actors c outside visited]
      · simp [Whole.step, withFrame, home]

private theorem run_frame {side : A → Bool} {h : Handlers A M O E S} {q out}
    (run : Machine.Run (Whole.step side h) q out) (actors : Finset A) (outside : Whole.Cells S)
    {t final} (success : out = .ok (t,final)) (visits : activated t.events ⊆ actors) :
    Machine.Run (Whole.step side h) (withFrame actors outside q) (.ok (t, frame actors final outside)) := by
  induction run generalizing t final with
  | fail => contradiction
  | @done q f step =>
    cases success
    have eq := step_frame side h q actors outside
    rw [step] at eq
    exact .done eq
  | @more q p n result step _ ih =>
    cases result with
    | error => contradiction
    | ok pair =>
      obtain ⟨tail, final⟩ := pair
      cases success
      have subsets : activated p.events ⊆ actors ∧ activated tail.events ⊆ actors := by
        simpa [activated, Finset.union_subset_iff] using visits
      have eq := step_frame side h q actors outside
      rw [step] at eq
      exact .more (eq subsets.1) (ih rfl subsets.2)

/-- Change arbitrary initial cells outside an observed successful footprint.
Wire, stamped activations, and their order stay identical; the returned store
uses the original final value on the footprint and the new initial value elsewhere. -/
theorem replay {side : A → Bool} {h : Handlers A M O E S} {c final : Whole.Cells S}
    {r : Request A M} {tr : Whole.Trace A M O} (success : .ok (tr,final) ∈ Whole.execute side h c r)
    (changed : Whole.Cells S) (agree : ∀ a ∈ activated tr.events, c a = changed a) :
    .ok (tr, frame (activated tr.events) final changed) ∈ Whole.execute side h changed r := by
  have same : frame (activated tr.events) c changed = changed := by
    funext a
    by_cases visited : a ∈ activated tr.events <;> simp [frame, visited, agree]
  have framed := run_frame (Machine.mem_eval_iff.mp success) (activated tr.events) changed rfl (by rfl)
  apply Machine.mem_eval_iff.mpr
  simpa [withFrame, Whole.start, same] using framed

theorem untouched {side : A → Bool} {h : Handlers A M O E S} {c final : Whole.Cells S}
    {r : Request A M} {tr : Whole.Trace A M O} (success : .ok (tr,final) ∈ Whole.execute side h c r)
    {a : A} (absent : a ∉ activated tr.events) : final a = c a := by
  have replayed := replay success c (fun _ _ => rfl)
  have eq := congrArg (fun p : Whole.Trace A M O × Whole.Cells S => p.2 a)
    (Except.ok.inj (Part.mem_unique success replayed))
  simpa [frame, absent] using eq

/-- The same frame law holds for the actual saturated family with its wire hidden. -/
theorem close_replay {h : Handlers A M O E S} {c final : Whole.Cells S}
    {r : Request A M} {events : List (Delivery A M × O)} (success : .ok (events,final) ∈ close h c r)
    (changed : Whole.Cells S) (agree : ∀ a ∈ activated events, c a = changed a) :
    .ok (events, frame (activated events) final changed) ∈ close h changed r := by
  let side : A → Bool := fun _ => false
  rw [close_eq_whole side h, Part.mem_map_iff] at success ⊢
  obtain ⟨out, run, eq⟩ := success
  cases out with
  | error => contradiction
  | ok pair =>
    obtain ⟨t,f⟩ := pair
    cases eq
    exact ⟨_, replay run changed agree, rfl⟩

/-- Both roots are first observed from the same store. Disjoint *actual*
footprints let either root run second without altering its transcript, and the
two orders yield the same full store. Each root keeps its own trace. -/
theorem disjoint_roots {side : A → Bool} {h : Handlers A M O E S}
    {c leftFinal rightFinal : Whole.Cells S} {left right : Request A M}
    {lt rt : Whole.Trace A M O}
    (first : .ok (lt,leftFinal) ∈ Whole.execute side h c left)
    (second : .ok (rt,rightFinal) ∈ Whole.execute side h c right)
    (apart : Disjoint (activated lt.events) (activated rt.events)) :
    let final := frame (activated rt.events) rightFinal leftFinal
    .ok (rt, final) ∈ Whole.execute side h leftFinal right ∧
    .ok (lt, final) ∈ Whole.execute side h rightFinal left := by
  have disj := Finset.disjoint_left.mp apart
  have afterLeft := replay second leftFinal fun a hr =>
    (untouched first (fun hl => disj hl hr)).symm
  have afterRight := replay first rightFinal fun a hl =>
    (untouched second (disj hl)).symm
  have same : frame (activated rt.events) rightFinal leftFinal =
      frame (activated lt.events) leftFinal rightFinal := by
    funext a
    by_cases hl : a ∈ activated lt.events
    · simp [frame, hl, disj hl]
    · by_cases hr : a ∈ activated rt.events
      · simp [frame, hr, hl]
      · simp [frame, hl, hr, untouched first hl, untouched second hr]
  exact ⟨afterLeft, same ▸ afterRight⟩

private theorem invariant_step {side : A → Bool} {h : Handlers A M O E S}
    (P : (a : A) → S a → Prop)
    (preserved : ∀ d s response next, P d.target s →
      h d.target s d = .ok (response,next) → P d.target next)
    (q : Whole.State A M S) (initial : ∀ a, P a (q.cells a)) :
    match Whole.step side h q with
    | .fail _ => True
    | .done final => ∀ a, P a (final a)
    | .more _ n => ∀ a, P a (n.cells a) := by
  obtain ⟨owner, jobs, c⟩ := q
  cases jobs with
  | nil => exact initial
  | cons task jobs =>
    cases task with
    | returnToCaller => exact initial
    | issue d =>
      by_cases home : side d.target = owner
      · cases fired : h d.target (c d.target) d with
        | error => simp [Whole.step, home, fired]
        | ok pair =>
          obtain ⟨response,next⟩ := pair
          simp only [Whole.step, home, if_pos, fired]
          intro a
          by_cases same : a = d.target
          · subst a; simpa using preserved d _ _ _ (initial _) fired
          · simpa [Function.update_of_ne same] using initial a
      · simpa [Whole.step, home] using initial

private theorem invariant_run {side : A → Bool} {h : Handlers A M O E S}
    (P : (a : A) → S a → Prop)
    (preserved : ∀ (d : Delivery A M) s response next, P d.target s →
      h d.target s d = .ok (response,next) → P d.target next)
    {q out} (run : Machine.Run (Whole.step side h) q out) (initial : ∀ a, P a (q.cells a))
    {t final} (success : out = .ok (t,final)) : ∀ a, P a (final a) := by
  induction run generalizing t final with
  | fail => contradiction
  | @done q f step =>
    cases success
    have ok := invariant_step (side := side) P preserved q initial
    rwa [step] at ok
  | @more q p n x step _ ih =>
    cases x with
    | error => contradiction
    | ok pair =>
      obtain ⟨t,f⟩ := pair
      cases success
      have ok := invariant_step (side := side) P preserved q initial
      rw [step] at ok
      exact ih ok rfl

/-- A predicate on each actor's own typed cell is an invariant of successful
root execution when the addressed handler preserves it on every successful call. -/
theorem local_invariants {side : A → Bool} {h : Handlers A M O E S}
    (P : (a : A) → S a → Prop)
    (preserved : ∀ (d : Delivery A M) s response next, P d.target s →
      h d.target s d = .ok (response,next) → P d.target next)
    {c final : Whole.Cells S} {r : Request A M} {tr : Whole.Trace A M O}
    (initial : ∀ a, P a (c a)) (success : .ok (tr,final) ∈ Whole.execute side h c r) :
    ∀ a, P a (final a) :=
  invariant_run P preserved (Machine.mem_eval_iff.mp success) initial rfl

end LEE.Component.Locality
