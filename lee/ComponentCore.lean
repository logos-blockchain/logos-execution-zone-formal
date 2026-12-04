import ActorCoalgebra
import PartialIteration

/-! # Partial state-based components

The domain of a component consists of the inputs for which it returns a finite
outcome. A defined error is a rejection. Successful steps return a value and a
successor. Total actor coalgebras embed by taking the domain to be all inputs.
-/
set_option autoImplicit false
namespace LEE.Component

abbrev Open (I O E S : Type) := S → I → Part (Except E (O × S))

def embed {I O E S : Type} (h : S → I → Except E (O × S)) : Open I O E S :=
  fun s i => Part.some ((Mealy.bundle h).str s i)

structure Request (A M : Type) where
  target : A
  message : M
  deriving DecidableEq, Repr

structure Delivery (A M : Type) where
  sender : Option A
  target : A
  message : M
  deriving DecidableEq, Repr

def stamp {A M : Type} (sender : Option A) (r : Request A M) : Delivery A M :=
  ⟨sender, r.target, r.message⟩

structure Response (A M O : Type) where
  observation : O
  children : List (Request A M)

/-- A total transition of the actor coalgebra on its own state type. -/
abbrev Handler (A M O E S : Type) := S → Mealy.Step (Delivery A M) (Response A M O) E S

abbrev Handlers (A M O E : Type) (S : A → Type) := (a : A) → Handler A M O E (S a)

inductive Failure (E : Type) where
  | handler (reason : E)
  | protocol
  deriving DecidableEq, Repr

inductive Port (D : Type) where
  | call (delivery : D)
  | returned
  deriving DecidableEq, Repr

inductive Input (R W : Type) where
  | start (root : R)
  | incoming (port : W)
  deriving DecidableEq, Repr

structure Burst (W O : Type) where
  events : List O
  next : Option W
  deriving DecidableEq, Repr

structure Transcript (W O : Type) where
  wire : List (Bool × W)
  events : List O
  deriving DecidableEq, Repr

end LEE.Component
