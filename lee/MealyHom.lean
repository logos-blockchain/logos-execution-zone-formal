import ActorCoalgebra

/-! # Homomorphisms of bundled actor coalgebras

Mathlib's commuting square says exactly that a map on states preserves the error
or output of each activation and takes its successor to the corresponding
successor. The behavior map is such a homomorphism into the QPF destructor.
-/
set_option autoImplicit false
namespace LEE.Mealy

variable {I O E S T : Type}
variable {h : S → I → Except E (O × S)} {g : T → I → Except E (O × T)}

abbrev Hom (h : S → I → Except E (O × S)) (g : T → I → Except E (O × T)) :=
  CategoryTheory.Endofunctor.Coalgebra.Hom (bundle h) (bundle g)

theorem hom_step (φ : Hom h g) (s : S) (i : I) :
    g (φ.f s) i = Except.map (Prod.map id φ.f) (h s i) :=
  congrFun (congrFun φ.h.symm s) i

def homOfStep (f : S → T) (commute : ∀ s i, g (f s) i = Except.map (Prod.map id f) (h s i)) :
    Hom h g where
  f := f
  h := funext fun s => funext fun i => (commute s i).symm

def behaviorStep (I O E : Type) : Behavior I O E → I → Except E (O × Behavior I O E) :=
  QPF.Cofix.dest

def behaviorHom (h : S → I → Except E (O × S)) : Hom h (behaviorStep I O E) :=
  homOfStep (behavior h) fun s i => congrFun (dest_behavior h s) i

@[simp] theorem behaviorHom_apply (h : S → I → Except E (O × S)) (s : S) :
    (behaviorHom h).f s = behavior h s := rfl

end LEE.Mealy
