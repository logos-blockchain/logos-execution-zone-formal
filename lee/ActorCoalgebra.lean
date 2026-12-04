import ActorBisimulation
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Types
import Mathlib.Control.Bifunctor
import Mathlib.Data.QPF.Univariate.Basic

/-! # An actor as a Mathlib coalgebra

One activation yields an observable error, or an output and a successor. The
underlying functor composes existing lawful functors. A polynomial presentation
lets us use Mathlib's final coalgebra and coinduction for this same functor.
-/

set_option autoImplicit false
namespace LEE.Mealy

open CategoryTheory

abbrev Step (I O E : Type) := _root_.Functor.Comp (ReaderT I (Except E)) (Prod O)

/-- Bundle an executable handler as a coalgebra in the category of types. -/
def bundle {I O E S : Type} (handler : S → I → Except E (O × S)) :
    Endofunctor.Coalgebra (ofTypeFunctor (Step I O E)) :=
  ⟨S, handler⟩

private def visible {E O S : Type} : Except E (O × S) → Except E O
  | .error e => .error e
  | .ok (o, _) => .ok o

private def succeeds {E O : Type} : Except E O → Prop
  | .error _ => False
  | .ok _ => True

/-- A shape assigns one observable result to each input. Exactly the successful inputs branch. -/
private def shape (I O E : Type) : PFunctor where
  A := I → Except E O
  B a := {i : I // succeeds (a i)}

private def successor {E O S : Type} : (x : Except E (O × S)) → succeeds (visible x) → S
  | .ok (_, s) => fun _ => s
  | .error _ => False.elim

private def restore {E O S : Type} : (a : Except E O) → (succeeds a → S) → Except E (O × S)
  | .error e => fun _ => .error e
  | .ok o => fun get => .ok (o, get trivial)

private theorem restore_successor {E O S : Type} (x : Except E (O × S)) :
    restore (visible x) (successor x) = x := by cases x <;> rfl

private theorem restore_map {E O S T : Type} (a : Except E O) (get : succeeds a → S) (f : S → T) :
    restore a (fun h => f (get h)) = Except.map (Prod.map id f) (restore a get) := by cases a <;> rfl

private def pack {I O E S : Type} (k : Step I O E S) : (shape I O E).Obj S :=
  ⟨fun i => visible (k i), fun j => successor (k j.1) j.2⟩

private def unpack {I O E S : Type} (p : (shape I O E).Obj S) : Step I O E S :=
  fun i => restore (p.1 i) (fun h => p.2 ⟨i, h⟩)

private theorem unpack_pack {I O E S : Type} (k : Step I O E S) : unpack (pack k) = k :=
  funext fun i => restore_successor (k i)

private theorem unpack_map {I O E S T : Type} (f : S → T) (p : (shape I O E).Obj S) :
    unpack ((shape I O E).map f p) = f <$> unpack p :=
  funext fun i => restore_map (p.1 i) (fun h => p.2 ⟨i, h⟩) f

scoped instance stepQPF (I O E : Type) : QPF (Step I O E) where
  P := shape I O E
  abs := unpack
  repr := pack
  abs_repr := unpack_pack
  abs_map := unpack_map

/-- The complete observable behavior of a state, provided by Mathlib. -/
abbrev Behavior (I O E : Type) := QPF.Cofix (Step I O E)

def behavior {I O E S : Type} (handler : S → I → Except E (O × S)) : S → Behavior I O E :=
  QPF.Cofix.corec (F := Step I O E) handler

theorem dest_behavior {I O E S : Type} (handler : S → I → Except E (O × S)) (s : S) :
    (behavior handler s).dest = (behavior handler <$> handler s : Step I O E _) :=
  QPF.Cofix.dest_corec (F := Step I O E) handler s

end LEE.Mealy

namespace LEE.Actor
open LEE.Mealy
open scoped LEE.Mealy

private def mapNext {O E S T : Type} (f : S → T) : Except E (O × S) → Except E (O × T) :=
  Except.map (Prod.map id f)

private theorem pairMatch {S T B E O : Type} {R : S → T → Prop} {R' : B → B → Prop}
    (l : S → B) (r : T → B) (embed : ∀ s t, R s t → R' (l s) (r t))
    {x : Except E (O × S)} {y : Except E (O × T)} (agrees : Match R x y) :
    ∃ z : Except E (O × {p : B × B // R' p.1 p.2}),
      mapNext (fun a => a.1.1) z = mapNext l x ∧ mapNext (fun a => a.1.2) z = mapNext r y := by
  cases x with
  | error e =>
    cases y with
    | error e' =>
      change e = e' at agrees
      subst e'
      exact ⟨.error e, rfl, rfl⟩
    | ok v => cases agrees
  | ok u =>
    obtain ⟨o, a⟩ := u
    cases y with
    | error e => cases agrees
    | ok v =>
      obtain ⟨o', b⟩ := v
      obtain ⟨same, related⟩ := agrees
      change o = o' at same
      subst o'
      exact ⟨.ok (o, ⟨(l a, r b), embed a b related⟩), rfl, rfl⟩

private theorem matchFromMaps {S T B E O : Type} (l : S → B) (r : T → B)
    (x : Except E (O × S)) (y : Except E (O × T)) (same : mapNext l x = mapNext r y) :
    Match (fun s t => l s = r t) x y := by
  cases x with
  | error e =>
    cases y with
    | error e' => exact Except.error.inj same
    | ok p => cases same
  | ok p =>
    obtain ⟨o, a⟩ := p
    cases y with
    | error e => cases same
    | ok p =>
      obtain ⟨o', b⟩ := p
      simpa [mapNext, Except.map, Prod.map, Match] using same

/-- Heterogeneous bisimilarity is equality in Mathlib's final coalgebra. -/
theorem bisimilar_iff_equal_behavior {I O E S T : Type}
    (c : Coalgebra I O E S) (d : Coalgebra I O E T) (s : S) (t : T) :
    Bisimilar c d s t ↔ behavior c s = behavior d t := by
  constructor
  · rintro ⟨R, closed, related⟩
    let same (x y : Behavior I O E) := ∃ a b, R a b ∧ x = behavior c a ∧ y = behavior d b
    apply QPF.Cofix.bisim same _ _ _ ⟨s, t, related, rfl, rfl⟩
    rintro x y ⟨a, b, hr, rfl, rfl⟩
    rw [dest_behavior, dest_behavior]
    have embed (u v) (h : R u v) : same (behavior c u) (behavior d v) := ⟨u, v, h, rfl, rfl⟩
    choose z left right using fun i => pairMatch (behavior c) (behavior d) embed (closed a b hr i)
    exact ⟨z, funext left, funext right⟩
  · intro eq
    refine ⟨fun a b => behavior c a = behavior d b, ?_, eq⟩
    intro a b h i
    have same := congrArg QPF.Cofix.dest h
    rw [dest_behavior, dest_behavior] at same
    exact matchFromMaps (behavior c) (behavior d) _ _ (congrFun same i)

end LEE.Actor
