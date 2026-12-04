import ComponentRoutedLEE
import ComponentWhole

/-! # Reference worklist with addressed returns

The whole machine stores the actual caller in each return frame. This records
every leaf crossing even when several leaves lie on the same side of a cut.
-/
set_option autoImplicit false
namespace LEE.Component.RoutedLEE.WholeK

variable {K A M O E : Type} {S : A → Type}

inductive Action (K A M : Type) where
  | issue (d : Delivery A M)
  | back (dst : K)
  deriving DecidableEq, Repr

structure State (K A M : Type) (S : A → Type) where
  owner : K
  agenda : List (Action K A M)
  cells : Whole.Cells S

def children (a : A) (rs : List (Request A M)) : List (Action K A M) :=
  (rs.map (stamp (some a))).map Action.issue

def step [DecidableEq K] [DecidableEq A] (place : A → K) (h : Handlers A M O E S)
    (q : State K A M S) :
    Machine.Move Empty (Mark K A M O) (Failure E) (State K A M S) (Whole.Cells S) :=
  match q.agenda with
  | [] => .done q.cells
  | .back dst :: rest =>
    .more ⟨[], [.crossing q.owner dst .returned]⟩ ⟨dst, rest, q.cells⟩
  | .issue d :: rest =>
    let dst := place d.target
    if dst = q.owner then
      match h d.target (q.cells d.target) d with
      | .error e => .fail (.handler e)
      | .ok (r,s) =>
        .more ⟨[], [.activation d r.observation]⟩
          ⟨q.owner, children d.target r.children ++ rest, Function.update q.cells d.target s⟩
    else
      .more ⟨[], [.crossing q.owner dst (.call d)]⟩
        ⟨dst, .issue d :: .back q.owner :: rest, q.cells⟩

def start (place : A → K) (c : Whole.Cells S) (root : Request A M) : State K A M S :=
  ⟨place root.target, [.issue (stamp none root)], c⟩

def execute [DecidableEq K] [DecidableEq A] (place : A → K) (h : Handlers A M O E S)
    (c : Whole.Cells S) (root : Request A M) :=
  Machine.eval (step place h) (start place c root)

/-- A crossing request names a sender in the active leaf. Each return resumes
another leaf, and the remaining agenda is valid for that caller. -/
def Valid (place : A → K) (k : K) : List (Action K A M) → Prop
  | [] => True
  | .back dst :: rest => dst ≠ k ∧ Valid place dst rest
  | .issue d :: rest =>
    (place d.target = k ∨ ∃ a, d.sender = some a ∧ place a = k) ∧ Valid place k rest

private theorem valid_children {place : A → K} {k : K} {rest : List (Action K A M)}
    {a : A} (home : place a = k) (rs : List (Request A M)) (tail : Valid place k rest) :
    Valid place k (children a rs ++ rest) := by
  induction rs with
  | nil => exact tail
  | cons r rs ih => exact ⟨.inr ⟨a, rfl, home⟩, ih⟩

theorem start_valid (place : A → K) (r : Request A M) :
    Valid place (place r.target) [.issue (stamp none r)] := ⟨.inl rfl, trivial⟩

theorem step_valid [DecidableEq K] [DecidableEq A] {place : A → K} {h : Handlers A M O E S}
    {q n : State K A M S} {t} (valid : Valid place q.owner q.agenda)
    (next : step place h q = .more t n) : Valid place n.owner n.agenda := by
  obtain ⟨k, agenda, cells⟩ := q
  cases agenda with
  | nil => cases next
  | cons a rest =>
    cases a with
    | back dst => cases next; exact valid.2
    | issue d =>
      by_cases home : place d.target = k
      · cases fired : h d.target (cells d.target) d with
        | error e => simp [step, home, fired] at next
        | ok pair =>
          obtain ⟨r,s⟩ := pair
          simp [step, home, fired] at next
          obtain ⟨rfl, rfl⟩ := next
          exact valid_children home _ valid.2
      · simp [step, home] at next
        obtain ⟨rfl, rfl⟩ := next
        exact ⟨.inl rfl, Ne.symm home, valid.2⟩

end LEE.Component.RoutedLEE.WholeK
