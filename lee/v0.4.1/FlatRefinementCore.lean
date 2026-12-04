import FlatWorkStack
import Refinement
import ComponentPartition

/-! # The canonical synchronous fragment at the ideal component interface -/
set_option autoImplicit false
namespace LEE.V041.FlatRefinement

open WorkStack (Actor Call Job Side Token)
open Component (Delivery Port Request)

abbrev side := Refinement.publicSide

abbrev number := Refinement.number

def request (receiver message : Nat) : Request Actor Nat := ⟨.hidden receiver, message⟩

def toDelivery : Job → Delivery Actor Nat
  | .priv d => ⟨d.sender, .hidden d.receiver, d.message⟩
  | .pub d => ⟨d.sender, .visible d.receiver, d.message⟩

def toCall (d : Delivery Actor Nat) : Call := ⟨d.sender, number d.target, d.message⟩

def program (h : WorkStack.Handler) : Component.Handlers Actor Nat Nat Unit (fun _ => Nat) :=
  fun a pre d => match h a (toCall d) pre with
    | none => .error ()
    | some r => .ok (⟨pre, r.sends.map fun (dst,msg) => ⟨dst,msg⟩⟩, r.post)

abbrev Event := Delivery Actor Nat × Nat

def logEntry (e : Event) : Call × Nat := (toCall e.1, e.2)

def sideLog (b : Bool) (events : List Event) : List (Call × Nat) :=
  (events.filter fun e => side e.1.target == b).map logEntry

def encode : Token → Bool × Port (Delivery Actor Nat)
  | .toPublic d => (false, .call (toDelivery (.pub d)))
  | .toPrivate d => (true, .call (toDelivery (.priv d)))
  | .endPublic => (true, .returned)
  | .endPrivate => (false, .returned)

def ports (w : List Token) := w.map encode

/-- A word supplied by private preparation names a private emitter on every
call into the public side. Public replay receives these calls as proven inputs. -/
def PublicOrigins (w : List Token) : Prop :=
  ∀ d, Token.toPublic d ∈ w → ∃ n, d.sender = some (.hidden n)

def localState (b : Bool) (s : Side) : Component.SideState side b Nat (fun _ => Nat) :=
  ⟨[], fun a => s.state (number a.val)⟩

/-- A single placement starts with its own cells and log. The public side of a private
root receives only the boundary. The play determines its new log entries and cells. -/
def SideAccepts (h : WorkStack.Handler) (b : Bool) (root : Option (Request Actor Nat))
    (s : Side) (w : List Token) (final : Side) : Prop :=
  ∃ chunks, Component.Plays b (Component.sessionEndpoints side (program h) b)
    (root.map Component.Input.start) (localState b s) (ports w) chunks (localState b final) ∧
    final.inputs = s.inputs ++ chunks.flatten.map logEntry

theorem initial_local (s t : Side) (b : Bool) :
    Component.Partition.initial side (Refinement.cells s t) b = localState b (if b then t else s) := by
  unfold Component.Partition.initial localState
  congr 1
  funext a
  obtain ⟨a, home⟩ := a
  cases a <;> cases b <;> first | rfl | contradiction

/-- Either closing marker and each directed delivery can be recovered from the wire. -/
theorem encode_injective : Function.Injective encode := by
  intro x y eq
  cases x <;> cases y <;> simp [encode, toDelivery] at eq ⊢
  all_goals obtain ⟨a,b,c⟩ := eq; cases_type Call; congr

end LEE.V041.FlatRefinement
