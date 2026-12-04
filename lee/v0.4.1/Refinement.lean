import WorkStackCore

/-! Canonical actor numbers, placement and the combined view of split stores
at the refinement boundary. -/
set_option autoImplicit false
namespace LEE.V041.Refinement
open WorkStack (Actor Side)

def number : Actor → Nat
  | .hidden n | .visible n => n

def publicSide : Actor → Bool
  | .hidden _ => false
  | .visible _ => true

def cells (s t : Side) : Actor → Nat
  | .hidden n => s.state n
  | .visible n => t.state n

end LEE.V041.Refinement
