import ComponentCore

/-! # Changes of state representation for partial components -/
set_option autoImplicit false
namespace LEE.Component

/-- Map the state of a successful result and preserve its output or rejection. -/
def mapState {S T O E : Type} (f : S → T) : Except E (O × S) → Except E (O × T) :=
  Except.map (Prod.map id f)

/-- Equality in `Part` reflects as well as preserves termination from mapped states. -/
def Commutes {I O E S T : Type} (f : S → T) (p : Open I O E S) (q : Open I O E T) : Prop :=
  ∀ s i, q (f s) i = Part.map (mapState f) (p s i)

/-- Two components can be compared through a common image even when neither
implementation maps directly to the other. -/
theorem Commutes.eq_of_common_image {I O E S T B : Type} {p : Open I O E S} {q : Open I O E T}
    {u : Open I O E B} {f : S → B} {g : T → B} (left : Commutes f p u) (right : Commutes g q u)
    {s : S} {t : T} (same : f s = g t) (i : I) :
    Part.map (mapState f) (p s i) = Part.map (mapState g) (q t i) :=
  (left s i).symm.trans ((congrArg (fun b => u b i) same).trans (right t i))

def mapCells {A : Type} {S T : A → Type} (f : (a : A) → S a → T a) (c : (a : A) → S a) :
    (a : A) → T a := fun a => f a (c a)

theorem mapCells_update {A : Type} [DecidableEq A] {S T : A → Type} (f : (a : A) → S a → T a)
    (c : (a : A) → S a) (a : A) (s : S a) :
    mapCells f (Function.update c a s) = Function.update (mapCells f c) a (f a s) := by
  funext b
  by_cases same : b = a
  · subst b; simp [mapCells]
  · simp only [mapCells, Function.update_of_ne same]

end LEE.Component
