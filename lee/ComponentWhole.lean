import ComponentMachine

/-! # Executing a family on one stack

Each handler reads and updates its own cell, then dispatch stamps the sender of
each child. The placement annotates the reference trace with calls and returns.
This interpreter takes a root and one store. It takes no predictions or wire as
input. Local stacks and component interaction do not enter its definition.
-/
set_option autoImplicit false
namespace LEE.Component.Whole

variable {A M O E : Type} {S : A → Type}

abbrev Cells (S : A → Type) := (a : A) → S a
abbrev Trace (A M O : Type) := Transcript (Port (Delivery A M)) (Delivery A M × O)

inductive Action (A M : Type) where
  | issue (d : Delivery A M)
  | returnToCaller
  deriving DecidableEq, Repr

structure State (A M : Type) (S : A → Type) where
  owner : Bool
  agenda : List (Action A M)
  cells : Cells S

def children (a : A) (rs : List (Request A M)) : List (Action A M) :=
  (rs.map (stamp (some a))).map Action.issue

def step [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S) (q : State A M S) :
    Machine.Move (Port (Delivery A M)) (Delivery A M × O) (Failure E) (State A M S) (Cells S) :=
  match q.agenda with
  | [] => .done q.cells
  | .returnToCaller :: rest =>
    .more ⟨[(q.owner, .returned)], []⟩ ⟨!q.owner, rest, q.cells⟩
  | .issue d :: rest =>
    if side d.target = q.owner then
      match h d.target (q.cells d.target) d with
      | .error e => .fail (.handler e)
      | .ok (r, s) =>
        .more ⟨[], [(d, r.observation)]⟩
          ⟨q.owner, children d.target r.children ++ rest, Function.update q.cells d.target s⟩
    else
      .more ⟨[(q.owner, .call d)], []⟩ ⟨!q.owner, .issue d :: .returnToCaller :: rest, q.cells⟩

def start (side : A → Bool) (c : Cells S) (root : Request A M) : State A M S :=
  ⟨side root.target, [.issue (stamp none root)], c⟩

def execute [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S) :
    Open (Request A M) (Trace A M O) (Failure E) (Cells S) := fun c root =>
  Machine.eval (step side h) (start side c root)

/-- Every crossing was issued by a component on the side currently running.
Upon return the suspended caller resumes. -/
def Valid (side : A → Bool) (b : Bool) : List (Action A M) → Prop
  | [] => True
  | .returnToCaller :: rest => Valid side (!b) rest
  | .issue d :: rest =>
    (side d.target = b ∨ ∃ a, d.sender = some a ∧ side a = b) ∧ Valid side b rest

private theorem valid_children {side : A → Bool} {b : Bool} {rest : List (Action A M)}
    {a : A} (home : side a = b) (rs : List (Request A M)) (tail : Valid side b rest) :
    Valid side b (children a rs ++ rest) := by
  induction rs with
  | nil => exact tail
  | cons r rs ih => exact ⟨.inr ⟨a, rfl, home⟩, ih⟩

theorem start_valid (side : A → Bool) (root : Request A M) :
    Valid side (side root.target) [.issue (stamp none root)] := ⟨.inl rfl, trivial⟩

theorem step_valid [DecidableEq A] {side : A → Bool} {h : Handlers A M O E S}
    {q q' : State A M S} {t} (ok : Valid side q.owner q.agenda)
    (next : step side h q = .more t q') : Valid side q'.owner q'.agenda := by
  obtain ⟨b, agenda, c⟩ := q
  cases agenda with
  | nil => cases next
  | cons a rest =>
    cases a with
    | returnToCaller => cases next; exact ok
    | issue d =>
      obtain ⟨_, tail⟩ := ok
      by_cases home : side d.target = b
      · cases hr : h d.target (c d.target) d with
        | error e => simp [step, home, hr] at next
        | ok pair =>
          obtain ⟨r,s⟩ := pair
          simp [step, home, hr] at next
          obtain ⟨rfl, rfl⟩ := next
          exact valid_children home _ tail
      · simp [step, home] at next
        obtain ⟨rfl, rfl⟩ := next
        refine ⟨.inl ?_, ?_⟩
        · cases b <;> cases eq : side d.target <;> simp_all
        · simpa [Valid] using tail

end LEE.Component.Whole
