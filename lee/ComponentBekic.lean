import PartialBekic
import ComponentInteraction

/-! # Fusing consecutive endpoint turns

Each burst yielding a port transfers control to the other endpoint. Bekič
elimination consequently lets the outer driver take a left turn followed,
when necessary, by a right turn. The interface exposes the same ordered
wire, chronological observations, rejection and final endpoint states as
ordinary interaction. -/
set_option autoImplicit false
namespace LEE.Component.PairedInteraction

variable {R W O E : Type} {S : Bool → Type}

structure Cursor (R W O : Type) (S : Bool → Type) where
  input : Input R W
  states : PairState S
  history : Transcript W O

abbrev Answer (W O E : Type) (S : Bool → Type) := Except E (Transcript W O × PairState S)

/-- One invocation knows its own cell and input. The driver stamps a yielded
port with the emitting side and resumes the other participant. -/
def turn (p : Endpoints R W O E S) (b : Bool) (q : Cursor R W O S) :
    Part (Answer W O E S ⊕ Cursor R W O S) :=
  (p b (q.states b) q.input).map fun
    | .error e => .inl (.error e)
    | .ok (⟨events,none⟩,u) => .inl (.ok (⟨q.history.wire,q.history.events ++ events⟩,putSide q.states b u))
    | .ok (⟨events,some w⟩,u) => .inr ⟨.incoming w,putSide q.states b u,
        ⟨q.history.wire ++ [(b,w)],q.history.events ++ events⟩⟩

def run (p : Endpoints R W O E S) (route : R → Bool) :
    Open R (Transcript W O) E (PairState S) := fun s r =>
  let left := PartialIteration.iterate (PartialIteration.paired (turn p false) (turn p true))
  let q : Cursor R W O S := ⟨.start r,s,⟨[],[]⟩⟩
  if route r then (turn p true q).bind (Sum.elim Part.some left) else left q

open private LEE.Component.Turn LEE.Component.Turn.mk LEE.Component.turnStep from ComponentInteraction
open LEE.Component (Turn turnStep)

private def pack (b : Bool) (q : Cursor R W O S) : Turn R W O S :=
  Turn.mk b q.input q.states q.history

/-- Compare each turn with the existing interaction step before applying
the generic two-state elimination law. -/
theorem interact_eq (p : Endpoints R W O E S) (route : R → Bool) :
    interact p route = run p route := by
  let encode : Cursor R W O S ⊕ Cursor R W O S → Turn R W O S := Sum.elim (pack false) (pack true)
  let joint := PartialIteration.alternating (turn p false) (turn p true)
  have step (z) : turnStep p (encode z) = (joint z).map (Sum.map id encode) := by
    cases z with
    | inl q | inr q =>
      simp only [joint,PartialIteration.alternating,encode,Sum.elim_inl,Sum.elim_inr,turnStep,pack,turn,Part.map_map]
      congr 1
      funext out
      cases out with
      | error => rfl
      | ok pair => obtain ⟨⟨events,port⟩,u⟩ := pair; cases port <;> rfl
  have eq (z) := PartialIteration.uniformity joint (turnStep p) encode step z
  rw [show PartialIteration.iterate joint = _ from PartialIteration.alternating_pairs (turn p false) (turn p true)] at eq
  funext s r
  let q : Cursor R W O S := ⟨.start r,s,⟨[],[]⟩⟩
  cases owner : route r with
  | false => simpa only [interact,run,owner,Bool.false_eq_true,if_false] using eq (.inl q)
  | true => simpa only [interact,run,owner,if_true] using eq (.inr q)

end LEE.Component.PairedInteraction
