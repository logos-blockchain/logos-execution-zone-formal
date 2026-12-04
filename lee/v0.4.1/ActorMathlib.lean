import ActorCoalgebra
import Model

/-! # The tagged model's actor observations in Mathlib

The native handler supplies an instance of the shared actor coalgebra.
-/

set_option autoImplicit false
namespace LEE.Actor

open LEE.Mealy
open scoped LEE.Mealy

theorem native_as_coalgebra (cap account : Nat) (view : Nat → Nat)
    (balance : Nat) (input : Input cap) :
    (bundle (native cap account view)).str balance input = native cap account view balance input := rfl

end LEE.Actor
