/-! Canonical synchronous delivery, state, dispatch and boundary vocabulary
shared by the v0.4.1 release projections. -/
set_option autoImplicit false
namespace LEE.V041.WorkStack

inductive Actor where
  | hidden (id : Nat)
  | visible (id : Nat)
  deriving DecidableEq, Repr

/-- The receiver's placement is supplied by the delivery tag. -/
structure Call where
  sender : Option Actor
  receiver : Nat
  message : Nat
  deriving DecidableEq, Repr

inductive Job where
  | priv (d : Call)
  | pub (d : Call)
  deriving DecidableEq, Repr

def FromPublic (d : Call) : Prop := ∃ id, d.sender = some (.visible id)

structure Response where
  post : Nat
  sends : List (Actor × Nat)

/-- Each guest sees its actual canonical delivery and its own staged pre-state. -/
abbrev Handler := Actor → Call → Nat → Option Response

structure Side where
  state : Nat → Nat
  inputs : List (Call × Nat)

def enqueue (sender : Actor) : Actor × Nat → Job
  | (.hidden id, msg) => .priv ⟨some sender, id, msg⟩
  | (.visible id, msg) => .pub ⟨some sender, id, msg⟩

def dispatch (h : Handler) (place : Nat → Actor) (d : Call) (s : Side) :
    Option (Side × List Job) := do
  let before := s.state d.receiver
  let sender := place d.receiver
  let response ← h sender d before
  let next : Side := ⟨fun id => if id = d.receiver then response.post else s.state id,
                      s.inputs ++ [(d, before)]⟩
  return (next, response.sends.map (enqueue sender))

inductive Token where
  | toPublic (d : Call)
  | toPrivate (d : Call)
  | endPublic
  | endPrivate
  deriving DecidableEq, Repr

end LEE.V041.WorkStack
