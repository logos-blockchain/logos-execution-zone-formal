import FlatRefinementCore
import ComponentWireAttempt
import TaggedMachine

/-! Adapt a canonical handler and boundary to the independently defined
component endpoint. Keep ideal-only diagnostics distinct on unauthenticated
input. Handler failures retain the responsible actor; protocol mismatches
retain the offset reported by the release when its error carries an index. -/
set_option autoImplicit false
namespace LEE.V041.IdealReplay
open WorkStack FlatRefinement
open Component.WireAttempt (Diagnostic)
abbrev EndpointResult := Component.WireAttempt.Result side Nat Nat Unit (fun _ => Nat)
abbrev EndpointCursor := Component.WireAttempt.Cursor side Nat Nat (fun _ => Nat)
abbrev EndpointError := Tagged.Error ⊕ Diagnostic Actor Unit
abbrev Observation := Except EndpointError Side

def endpoint (h : Handler) (s : Side) (w : List Token) : Part EndpointResult :=
  Component.WireAttempt.run side (fun a => program h a.val) (localState true s).cells (ports w)

def diagnostic (d : Diagnostic Actor Unit) : EndpointError :=
  match d.kind with
  | .handler a _ => .inl (.handler a)
  | .missingSender => .inl .missingSender
  | .boundaryMismatch => .inl (.boundaryMismatch d.offset)
  | .crossMessageMismatch => .inl (.crossMessageMismatch d.offset)
  | .incompleteBoundary => .inl .incompleteBoundary
  | .invalidOrigin | .protocol => .inr d

def observe (prior : List (Call × Nat)) : EndpointResult → Observation
  | .error d => .error (diagnostic d)
  | .ok (events,cells) => .ok ⟨fun n => cells ⟨.visible n,rfl⟩,prior ++ events.map logEntry⟩

def tagResult : Except Tagged.Error Side → Observation
  | .error e => .error (.inl e)
  | .ok s => .ok s

def independent (h : Handler) (s : Side) (w : List Token) : Part Observation :=
  (endpoint h s w).map (observe s.inputs)

end LEE.V041.IdealReplay
