import ComponentReplacement
import ComponentAddressed
import ActorCoalgebra

/-! # Behavioral replacement of synchronous actor families

All actors map to Mathlib's common behavior coalgebra. The existing heterogeneous
actor bisimulation theorem in `ActorMathlib` supplies the equivalence between
step matching and equality in that coalgebra. No state map between the two
implementations is assumed.
-/
set_option autoImplicit false
namespace LEE.Component

variable {A M O E : Type} {S T : A → Type}

abbrev ActorBehavior (A M O E : Type) := Mealy.Behavior (Delivery A M) (Response A M O) E

def behaviorCells (h : Handlers A M O E S) : Whole.Cells S → (A → ActorBehavior A M O E) :=
  mapCells (fun a => Mealy.behavior (h a))

private def behaviorHandlers (A M O E : Type) : Handlers A M O E (fun _ => ActorBehavior A M O E) :=
  fun _ => Mealy.behaviorStep _ _ _

/-- Equality of initial actor behaviors preserves the complete wire and
chronological activations. On success the final cells again have equal behaviors. -/
theorem whole_behavior_replacement [DecidableEq A] (side : A → Bool)
    (h : Handlers A M O E S) (g : Handlers A M O E T) (c : Whole.Cells S) (d : Whole.Cells T)
    (agree : ∀ a, Mealy.behavior (h a) (c a) = Mealy.behavior (g a) (d a)) (r : Request A M) :
    Part.map (mapState (behaviorCells h)) (Whole.execute side h c r) =
      Part.map (mapState (behaviorCells g)) (Whole.execute side g d r) :=
  whole_common_image side h g (behaviorHandlers A M O E)
    (fun a => Mealy.behaviorHom (h a)) (fun a => Mealy.behaviorHom (g a)) agree r

theorem close_behavior_replacement [DecidableEq A] (h : Handlers A M O E S) (g : Handlers A M O E T)
    (c : Whole.Cells S) (d : Whole.Cells T)
    (agree : ∀ a, Mealy.behavior (h a) (c a) = Mealy.behavior (g a) (d a)) (r : Request A M) :
    Part.map (mapState (behaviorCells h)) (close h c r) =
      Part.map (mapState (behaviorCells g)) (close g d r) :=
  Commutes.eq_of_common_image
    (close_hom h (behaviorHandlers A M O E) (fun a => Mealy.behaviorHom (h a)))
    (close_hom g (behaviorHandlers A M O E) (fun a => Mealy.behaviorHom (g a)))
    (funext agree) r

/-- The implementation-facing rule only tests each handler at its actual address.
The sender, payload, observation, and ordered child requests are still observable. -/
theorem addressed_bisimilar_replacement [DecidableEq A] (side : A → Bool)
    (h : Handlers A M O E S) (g : Handlers A M O E T) (c : Whole.Cells S) (d : Whole.Cells T)
    (related : ∀ a, Actor.Bisimilar (normalizeTargets h a) (normalizeTargets g a) (c a) (d a))
    (r : Request A M) :
    Part.map (mapState (behaviorCells (normalizeTargets h))) (Whole.execute side h c r) =
      Part.map (mapState (behaviorCells (normalizeTargets g))) (Whole.execute side g d r) := by
  simpa only [whole_normalizeTargets] using
    whole_behavior_replacement side (normalizeTargets h) (normalizeTargets g) c d
      (fun a => (Actor.bisimilar_iff_equal_behavior _ _ _ _).mp (related a)) r

/-- A successful transaction leaves the replacement valid for the next root,
with exactly the successful trace of the first implementation. -/
theorem bisimilar_after_success [DecidableEq A] (side : A → Bool)
    (h : Handlers A M O E S) (g : Handlers A M O E T) (c : Whole.Cells S) (d : Whole.Cells T)
    (related : ∀ a, Actor.Bisimilar (normalizeTargets h a) (normalizeTargets g a) (c a) (d a))
    {r : Request A M} {t : Whole.Trace A M O} {c' : Whole.Cells S}
    (success : .ok (t, c') ∈ Whole.execute side h c r) :
    ∃ d', .ok (t, d') ∈ Whole.execute side g d r ∧
      ∀ a, Actor.Bisimilar (normalizeTargets h a) (normalizeTargets g a) (c' a) (d' a) := by
  have image := Part.mem_map (mapState (behaviorCells (normalizeTargets h))) success
  rw [addressed_bisimilar_replacement side h g c d related r] at image
  obtain ⟨out, member, eq⟩ := (Part.mem_map_iff _).mp image
  cases out with
  | error => contradiction
  | ok p =>
    obtain ⟨tr, d'⟩ := p
    obtain ⟨rfl, same⟩ := Prod.mk.inj (Except.ok.inj eq)
    exact ⟨d', member, fun a => (Actor.bisimilar_iff_equal_behavior _ _ _ _).mpr (congrFun same.symm a)⟩

end LEE.Component
