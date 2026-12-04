import ComponentRouting
import Mathlib.Logic.Equiv.Prod

/-! # Grouping open routed components

A component owns a set of input addresses. Joining two components runs the
selected child until it finishes, rejects, or sends a packet outside the union.
The other child's state is inaccessible to that turn. Hiding an internal
connection changes which packets cause a yield at the group boundary.
-/
set_option autoImplicit false
namespace LEE.Component.Routing

variable {I O E S T U : Type}

structure Network (I O E S : Type) where
  owns : I → Bool
  run : Node I O E S

namespace Network

private def pass (s : S) (i : I) : Part (Result I O E S) := Part.some (.ok (⟨[], some i⟩, s))

/-- Dispatch once to the child owning the packet, updating only its state.
An external packet passes straight through. -/
def dispatch (a : Network I O E S) (b : Network I O E T) : Network I O E (S × T) where
  owns i := a.owns i || b.owns i
  run st i :=
    if a.owns i then Part.map (mapState (fun s => (s, st.2))) (a.run st.1 i)
    else if b.owns i then Part.map (mapState (fun t => (st.1, t))) (b.run st.2 i)
    else pass st i

/-- Binary open composition. A packet for a third participant leaves the group
and can later re-enter through either child. -/
def join (a : Network I O E S) (b : Network I O E T) : Network I O E (S × T) :=
  let d := dispatch a b
  ⟨d.owns, drive d.owns d.run⟩

/-- Routed composition exposes the external result of one coproduct feedback
loop. The feedback state includes the accumulated observations and both local states. -/
theorem join_feedback (a : Network I O E S) (b : Network I O E T) (st : S × T) (i : I) :
    (join a b).run st i =
      PartialIteration.feedback (feedbackPorts (dispatch a b).owns (dispatch a b).run) (st,i) :=
  (drive_feedback ..).symm

/-- Grouping the first two leaves agrees with selecting one leaf per turn. -/
theorem left_eq_flat (a : Network I O E S) (b : Network I O E T) (c : Network I O E U) :
    (join (join a b) c).run =
      drive (dispatch (dispatch a b) c).owns (dispatch (dispatch a b) c).run := by
  let ab := dispatch a b
  let flat := dispatch ab c
  let inner (i j : I) := if ab.owns i then ab.owns j else false
  have chunk : (dispatch (join a b) c).run = fun s i => drive (inner i) flat.run s i := by
    funext s i
    by_cases inside : ab.owns i = true
    · have law (x : S × T) (j : I) (hj : ab.owns j = true) :
          flat.run (x, s.2) j = Part.map (mapState (fun v => (v, s.2))) (ab.run x j) := by
        simp [flat, dispatch, hj]
      have same := drive_hom_on ab.owns ab.run flat.run (fun v => (v, s.2)) law s.1 i inside
      change (if ab.owns i then Part.map _ (drive ab.owns ab.run s.1 i) else _) = _
      simp only [inside, if_true, inner]
      exact same.symm
    · have outside : ab.owns i = false := by simpa using inside
      have skip : inner i = fun _ => false := by funext j; simp [inner, outside]
      rw [skip, drive_never]
      change (if ab.owns i then _ else _) = (if ab.owns i then _ else _)
      simp only [outside, Bool.false_eq_true, if_false]
  change drive flat.owns (dispatch (join a b) c).run = drive flat.owns flat.run
  rw [chunk]
  apply drive_staged
  intro i j kept
  by_cases initial : ab.owns i = true
  · have home : ab.owns j = true := by simpa [inner, initial] using kept
    simp [flat, dispatch, home]
  · simp [inner, initial] at kept

private theorem flatten_right (a : Network I O E S) (b : Network I O E T) (c : Network I O E U)
    (separate : ∀ i, (dispatch b c).owns i = true → a.owns i = false) :
    (join a (join b c)).run =
      drive (dispatch a (dispatch b c)).owns (dispatch a (dispatch b c)).run := by
  let bc := dispatch b c
  let flat := dispatch a bc
  let inner (i j : I) := if bc.owns i then bc.owns j else false
  have chunk : (dispatch a (join b c)).run = fun s i => drive (inner i) flat.run s i := by
    funext s i
    by_cases inside : bc.owns i = true
    · have law (x : T × U) (j : I) (hj : bc.owns j = true) :
          flat.run (s.1, x) j = Part.map (mapState (fun v => (s.1, v))) (bc.run x j) := by
        simp [flat, dispatch, hj, separate j hj]
      have same := drive_hom_on bc.owns bc.run flat.run (fun v => (s.1, v)) law s.2 i inside
      change (if a.owns i then _ else if bc.owns i then Part.map _ (drive bc.owns bc.run s.2 i) else _) = _
      simp only [separate i inside, Bool.false_eq_true, if_false, inside, if_true, inner]
      exact same.symm
    · have outside : bc.owns i = false := by simpa using inside
      have skip : inner i = fun _ => false := by funext j; simp [inner, outside]
      rw [skip, drive_never]
      change (if a.owns i then _ else if bc.owns i then _ else _) =
        (if a.owns i then _ else if bc.owns i then _ else _)
      simp only [outside, Bool.false_eq_true, if_false]
  change drive flat.owns (dispatch a (join b c)).run = drive flat.owns flat.run
  rw [chunk]
  apply drive_staged
  intro i j kept
  by_cases initial : bc.owns i = true
  · have home : bc.owns j = true := by simpa [inner, initial] using kept
    simp [flat, dispatch, home]
  · simp [inner, initial] at kept

private theorem mapState_comp {E O X Y Z : Type} (f : X → Y) (g : Y → Z) :
    mapState (O := O) (E := E) g ∘ mapState f = mapState (g ∘ f) := by
  funext out
  cases out <;> rfl

private theorem dispatch_assoc (a : Network I O E S) (b : Network I O E T) (c : Network I O E U) :
    Commutes (Equiv.prodAssoc S T U) (dispatch (dispatch a b) c).run (dispatch a (dispatch b c)).run := by
  rintro ⟨⟨s,t⟩,u⟩ i
  cases ha : a.owns i <;> cases hb : b.owns i <;> cases hc : c.owns i <;>
    simp [dispatch, ha, hb, hc, pass, Equiv.prodAssoc, Part.map_map, mapState_comp] <;> rfl

/-- Rebracketing three components preserves their open result and every leaf
state after the ordinary product associator. This law includes partial leaves,
arbitrary callbacks, an external yield, defined rejection and divergence. -/
theorem join_assoc (a : Network I O E S) (b : Network I O E T) (c : Network I O E U)
    (separate : ∀ i, (b.owns i || c.owns i) = true → a.owns i = false) :
    Commutes (Equiv.prodAssoc S T U) (join (join a b) c).run (join a (join b c)).run := by
  rw [left_eq_flat, flatten_right a b c separate]
  have owns : (dispatch a (dispatch b c)).owns = (dispatch (dispatch a b) c).owns := by
    funext i; simp [dispatch, Bool.or_assoc]
  rw [owns]
  exact drive_hom _ _ _ _ (dispatch_assoc a b c)

end Network
end LEE.Component.Routing
