import ComponentRoutedWhole
import ComponentClosed

/-! # Projecting the addressed whole stack to an arbitrary binary cut

A return between two locations in the same bucket disappears, but its saved
destination still determines how the following agenda must be projected.
The handlers and their dependently typed cells are identical in both machines.
-/
set_option autoImplicit false
namespace LEE.Component.RoutedLEE

variable {K A M O E : Type} {S : A → Type}

def projectTrace (cut : K → Bool) (t : Transcript Empty (Mark K A M O)) : Whole.Trace A M O :=
  ⟨cutWire cut t.events, observations t.events⟩

def projectResult (cut : K → Bool) :
    Machine.Result Empty (Mark K A M O) (Failure E) (Whole.Cells S) →
    Machine.Result (Port (Delivery A M)) (Delivery A M × O) (Failure E) (Whole.Cells S)
  | .error e => .error e
  | .ok (t,c) => .ok (projectTrace cut t, c)

private theorem project_prepend (cut : K → Bool) (t : Transcript Empty (Mark K A M O))
    (out : Machine.Result Empty (Mark K A M O) (Failure E) (Whole.Cells S)) :
    projectResult cut (Machine.prepend t out) =
      Machine.prepend (projectTrace cut t) (projectResult cut out) := by
  cases out with
  | error => rfl
  | ok pair => obtain ⟨u,c⟩ := pair; simp [projectResult, projectTrace, Machine.prepend, cutWire, observations]

private theorem empty_prepend {W X F V : Type} (out : Machine.Result W X F V) :
    Machine.prepend ⟨[],[]⟩ out = out := by
  cases out with
  | error => rfl
  | ok pair => obtain ⟨⟨_, _⟩,_⟩ := pair; rfl

private def agenda (cut : K → Bool) (owner : K) : List (WholeK.Action K A M) → List (Whole.Action A M)
  | [] => []
  | .issue d :: rest => .issue d :: agenda cut owner rest
  | .back dst :: rest =>
    if cut owner = cut dst then agenda cut dst rest else .returnToCaller :: agenda cut dst rest

private def repr (cut : K → Bool) (q : WholeK.State K A M S) : Whole.State A M S :=
  ⟨cut q.owner, agenda cut q.owner q.agenda, q.cells⟩

private theorem agenda_children (cut : K → Bool) (k : K) (a : A) (xs : List (Request A M))
    (rest : List (WholeK.Action K A M)) :
    agenda cut k (WholeK.children a xs ++ rest) = Whole.children a xs ++ agenda cut k rest := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons _) ih

/-- Leading hidden returns and at most one hidden reroute before the next
delivery. A retry has already reached the destination, even though its agenda
grew by a saved return. -/
private def skips [DecidableEq K] (place : A → K) (cut : K → Bool) (owner : K) :
    List (WholeK.Action K A M) → Nat
  | [] => 0
  | .issue d :: _ => if place d.target ≠ owner ∧ cut (place d.target) = cut owner then 1 else 0
  | .back dst :: rest => if cut owner = cut dst then skips place cut dst rest + 1 else 0

private def debt [DecidableEq K] (place : A → K) (cut : K → Bool) (q : WholeK.State K A M S) :=
  skips place cut q.owner q.agenda

private theorem opposite {a b : Bool} (ne : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

private theorem compare_step [DecidableEq K] [DecidableEq A] (place : A → K) (cut : K → Bool)
    (h : Handlers A M O E S) (q : WholeK.State K A M S) :
    match WholeK.step place h q with
    | .done f => Whole.step (cut ∘ place) h (repr cut q) = .done f
    | .fail e => Whole.step (cut ∘ place) h (repr cut q) = .fail e
    | .more t n =>
      (projectTrace cut t = ⟨[],[]⟩ ∧ repr cut q = repr cut n ∧ debt place cut n < debt place cut q) ∨
      Whole.step (cut ∘ place) h (repr cut q) = .more (projectTrace cut t) (repr cut n) := by
  obtain ⟨k, jobs, c⟩ := q
  cases jobs with
  | nil => rfl
  | cons a rest =>
    cases a with
    | back dst =>
      by_cases hidden : cut k = cut dst
      · left
        simp [projectTrace, cutWire, observations, repr, agenda, debt, skips, hidden]
      · right
        simp [Whole.step, repr, agenda, projectTrace, cutWire, observations, hidden, opposite (Ne.symm hidden)]
    | issue d =>
      by_cases same : place d.target = k
      · cases fired : h d.target (c d.target) d with
        | error e =>
          simp [WholeK.step, Whole.step, repr, agenda, same, fired]
        | ok pair =>
          obtain ⟨r,v⟩ := pair
          simp only [WholeK.step, same, if_pos, fired]
          right
          simp [Whole.step, repr, agenda, agenda_children, same, fired, projectTrace, cutWire, observations]
      · simp only [WholeK.step, if_neg same]
        by_cases hidden : cut (place d.target) = cut k
        · left
          simp [projectTrace, cutWire, observations, repr, agenda, debt, skips, same, hidden]
        · right
          simp [Whole.step, repr, agenda, projectTrace, cutWire, observations, hidden, Ne.symm hidden,
                opposite hidden]

private theorem project_run [DecidableEq K] [DecidableEq A] (cut : K → Bool)
    {place : A → K} {h : Handlers A M O E S} {q out}
    (run : Machine.Run (WholeK.step place h) q out) :
    Machine.Run (Whole.step (cut ∘ place) h) (repr cut q) (projectResult cut out) := by
  induction run with
  | @fail q e step =>
    have sim := compare_step place cut h q
    rw [step] at sim
    exact .fail sim
  | @done q f step =>
    have sim := compare_step place cut h q
    rw [step] at sim
    exact .done sim
  | @more q t n out step _ ih =>
    have sim := compare_step place cut h q
    rw [step] at sim
    rw [project_prepend]
    rcases sim with ⟨empty, same, _⟩ | advances
    · simpa [empty, same, empty_prepend] using ih
    · exact .more advances ih

private def Realizes [DecidableEq K] [DecidableEq A] (place : A → K) (cut : K → Bool)
    (h : Handlers A M O E S) (q : WholeK.State K A M S)
    (result : Machine.Result (Port (Delivery A M)) (Delivery A M × O) (Failure E) (Whole.Cells S)) : Prop :=
  ∃ x, Machine.Run (WholeK.step place h) q x ∧ projectResult cut x = result

private theorem realize_more [DecidableEq K] [DecidableEq A] {place : A → K} {cut : K → Bool}
    {h : Handlers A M O E S} {q t n out} (step : WholeK.step place h q = .more t n)
    (tail : Realizes place cut h n out) : Realizes place cut h q (Machine.prepend (projectTrace cut t) out) := by
  obtain ⟨x, run, rfl⟩ := tail
  exact ⟨_, .more step run, project_prepend cut t x⟩

private def Matches [DecidableEq K] [DecidableEq A] (place : A → K) (cut : K → Bool)
    (h : Handlers A M O E S) (q : WholeK.State K A M S) :
    Machine.Move (Port (Delivery A M)) (Delivery A M × O) (Failure E) (Whole.State A M S)
      (Whole.Cells S) → Prop
  | .done f => Realizes place cut h q (.ok (⟨[],[]⟩, f))
  | .fail e => Realizes place cut h q (.error e)
  | .more t u => ∃ n, repr cut n = u ∧ ∀ out, Realizes place cut h n out →
      Realizes place cut h q (Machine.prepend t out)

/-- Find the single fine step corresponding to the binary move, after finitely
many hidden location changes. This supplies the reverse implication without
assuming that the fine run terminates. -/
private theorem matching_step [DecidableEq K] [DecidableEq A] (place : A → K) (cut : K → Bool)
    (h : Handlers A M O E S) (q : WholeK.State K A M S) :
    Matches place cut h q (Whole.step (cut ∘ place) h (repr cut q)) := by
  generalize eq : debt place cut q = n
  induction n using Nat.strong_induction_on generalizing q
  rename_i n ih
  have sim := compare_step place cut h q
  cases step : WholeK.step place h q with
  | done f =>
    rw [step] at sim
    rw [sim]
    exact ⟨_, .done step, rfl⟩
  | fail e =>
    rw [step] at sim
    rw [sim]
    exact ⟨_, .fail step, rfl⟩
  | more t next =>
    rw [step] at sim
    rcases sim with ⟨empty, same, decrease⟩ | advances
    · have ready := ih (debt place cut next) (eq ▸ decrease) next rfl
      have silent {out} (r : Realizes place cut h next out) : Realizes place cut h q out := by
        simpa [empty, empty_prepend] using realize_more step r
      rw [same]
      cases binary : Whole.step (cut ∘ place) h (repr cut next) with
      | fail | done => rw [binary] at ready; exact silent ready
      | more =>
        rw [binary] at ready
        obtain ⟨n', rep, later⟩ := ready
        exact ⟨n', rep, fun out r => silent (later out r)⟩
    · rw [advances]
      exact ⟨next, rfl, fun _ tail => realize_more step tail⟩

private theorem realize_run [DecidableEq K] [DecidableEq A] (place : A → K) (cut : K → Bool)
    {h : Handlers A M O E S} {q out}
    (run : Machine.Run (Whole.step (cut ∘ place) h) (repr cut q) out) :
    Realizes place cut h q out := by
  generalize state : repr cut q = u at run
  induction run generalizing q with
  | done eq | fail eq =>
    have ready := matching_step place cut h q
    rw [state, eq] at ready
    exact ready
  | more eq _ ih =>
    have ready := matching_step place cut h q
    rw [state, eq] at ready
    obtain ⟨n, rep, later⟩ := ready
    exact later _ (ih rep)

/-- Grouping location addresses by any binary cut recovers the independent
binary whole machine, including its directed wire, ordered activations,
final cells, failures and absence of a finite outcome. -/
theorem project_whole [DecidableEq K] [DecidableEq A] (place : A → K) (cut : K → Bool)
    (h : Handlers A M O E S) (c : Whole.Cells S) (r : Request A M) :
    Part.map (projectResult cut) (WholeK.execute place h c r) = Whole.execute (cut ∘ place) h c r := by
  apply Part.ext
  intro out
  rw [Part.mem_map_iff]
  constructor
  · rintro ⟨x, run, rfl⟩
    exact Machine.mem_eval_iff.mpr (project_run cut (Machine.mem_eval_iff.mp run))
  · intro run
    obtain ⟨x, fine, equal⟩ := realize_run place cut (q := WholeK.start place c r)
      (Machine.mem_eval_iff.mp run)
    exact ⟨x, Machine.mem_eval_iff.mpr fine, equal⟩

/-- Forgetting the projected wire gives the existing closed actor family. -/
theorem project_close [DecidableEq K] [DecidableEq A] (place : A → K) (cut : K → Bool)
    (h : Handlers A M O E S) (c : Whole.Cells S) (r : Request A M) :
    Part.map (dropWire ∘ projectResult cut) (WholeK.execute place h c r) = close h c r := by
  rw [← Part.map_map, project_whole, close_eq_whole (cut ∘ place)]

end LEE.Component.RoutedLEE
