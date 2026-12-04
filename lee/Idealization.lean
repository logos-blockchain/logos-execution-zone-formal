import ActorCoalgebra

/-!
# A finite idealization of synchronous delivery

The input is a root delivery and one initial cell per actor. Each activation may emit an
ordered list of one-way deliveries. A callback is a fresh delivery. Each handler reads
and replaces its own cell before any child runs. The scheduler runs descendants before
later siblings. Payloads have no implicit authority or authenticated sender in this model.
-/

set_option autoImplicit false
namespace LEE.Ideal

structure Delivery (A I : Type) where
  target : A
  input : I
  deriving DecidableEq, Repr

structure Response (A I O : Type) where
  observation : O
  children : List (Delivery A I)

abbrev Handlers (A I O E S : Type) :=
  A → S → Mealy.Step I (Response A I O) E S

variable {A I O E S : Type}

/-- The observer sees each delivered input and its handler's output, in delivery order. -/
abbrev Activation (A I O : Type) := Delivery A I × O

structure Frame (A I : Type) where
  actor : A
  pending : List (Delivery A I)

structure Whole (A I S : Type) where
  frames : List (Frame A I)
  cells : A → S

/-- The root starts on its target's side. The outer frame stands for the transaction driver. -/
def start (root : Delivery A I) (cells : A → S) : Whole A I S :=
  ⟨[⟨root.target, [root]⟩], cells⟩

inductive Step (E L C : Type) where
  | done
  | reject (reason : E)
  | blocked
  | move (label : L) (next : C)

/-- Whole execution knows nothing about placement. An empty frame returns to its caller. -/
def wholeStep [DecidableEq A] (h : Handlers A I O E S) (w : Whole A I S) :
    Step E (Option (Activation A I O)) (Whole A I S) :=
  match w.frames with
  | [] => .done
  | ⟨_, []⟩ :: tail => .move none ⟨tail, w.cells⟩
  | ⟨a, d :: ds⟩ :: tail =>
    match h d.target (w.cells d.target) d.input with
    | .error e => .reject e
    | .ok (r, s) =>
      .move (some (d, r.observation))
        ⟨⟨d.target, r.children⟩ :: ⟨a, ds⟩ :: tail,
          fun i => if i = d.target then s else w.cells i⟩

/-- The transaction observer sees the rejection reason or the complete ordered activations
and final cells. A finite prefix has no committed outputs. Fuel bounds the number of
interpreter steps inspected, including the final completion check. -/
inductive Outcome (E L V : Type) where
  | exhausted
  | blocked
  | rejected (reason : E)
  | finished (labels : List L) (value : V)
  deriving DecidableEq, Repr

variable {L C V : Type}

def Outcome.prepend (l : L) : Outcome E L V → Outcome E L V
  | .finished ls v => .finished (l :: ls) v
  | .exhausted => .exhausted
  | .blocked => .blocked
  | .rejected e => .rejected e

def execute (step : C → Step E L C) (observe : C → V) : Nat → C → Outcome E L V
  | 0, _ => .exhausted
  | n + 1, c =>
    match step c with
    | .done => .finished [] (observe c)
    | .blocked => .blocked
    | .reject e => .rejected e
    | .move l c' => (execute step observe n c').prepend l

/-- A root is admissible for a successful trace exactly when some finite execution
completes with that trace and state. Infinite cascades have no successful witness. -/
def WholeAccepts [DecidableEq A] (h : Handlers A I O E S) (root : Delivery A I)
    (initial : A → S) (observed : List (Activation A I O)) (final : A → S) : Prop :=
  ∃ n ticks, execute (wholeStep h) Whole.cells n (start root initial) = .finished ticks final ∧
    ticks.filterMap id = observed

namespace SchedulingExample

inductive Command where
  | root | spawn | bump | read
  deriving DecidableEq, Repr

open Command

/-- The root stores 10 before it emits a peer call and a local read. The peer sends
a callback that increments the root actor's latest cell. Each activation reports the
value it actually read. A delivery to the wrong actor rejects. -/
def actors : Handlers Bool Command Nat Unit Nat := fun actor s input =>
  match actor, input with
  | false, .root => .ok (⟨s, [⟨true, .spawn⟩, ⟨false, .read⟩]⟩, 10)
  | true, .spawn => .ok (⟨s, [⟨false, .bump⟩]⟩, s)
  | false, .bump => .ok (⟨s, []⟩, s + 1)
  | false, .read => .ok (⟨s, []⟩, s)
  | _, _ => .error ()

def request : Delivery Bool Command := ⟨false, .root⟩

/-- All four handler reads and the final cells of this completed oracle run.
The callback sees 10 from the root and the later sibling sees 11 from the
callback. Nine fuel units reach the last close but cannot report completion. -/
theorem depth_first_sibling_read :
    let initial := start request (fun a => if a then 17 else 0)
    let run := execute (wholeStep actors) (fun q => (q.cells false,q.cells true))
    run 9 initial = .exhausted ∧
      run 10 initial = .finished
        [some (⟨false, root⟩, 0), some (⟨true, spawn⟩, 17), some (⟨false, bump⟩, 10),
         none, none, some (⟨false, read⟩, 11), none, none, none] (11,17) := ⟨rfl,rfl⟩

/-- A competing scheduler retains FIFO order, appending children behind pending deliveries.
It uses the very same handlers, input and initial state as the depth-first examples. -/
private def fifoStep (q : List (Delivery Bool Command) × (Bool → Nat)) :
    Step Unit (Activation Bool Command Nat) (List (Delivery Bool Command) × (Bool → Nat)) :=
  match q.1 with
  | [] => .done
  | d :: ds =>
    match actors d.target (q.2 d.target) d.input with
    | .error e => .reject e
    | .ok (r, s) => .move (d, r.observation)
        (ds ++ r.children, fun a => if a = d.target then s else q.2 a)

/-- Both choices reach the same stored values. The sibling's own observable read changes. -/
theorem fifo_sibling_read :
    execute fifoStep (fun q => (q.2 false, q.2 true)) 10
      ([request], fun a => if a then 17 else 0) =
        .finished [(⟨false, root⟩, 0), (⟨true, spawn⟩, 17), (⟨false, read⟩, 10),
                   (⟨false, bump⟩, 10)] (11, 17) := by rfl

end SchedulingExample
end LEE.Ideal
