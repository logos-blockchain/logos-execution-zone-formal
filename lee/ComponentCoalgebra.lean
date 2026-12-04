import ComponentHistory

/-! A partial component as a Mathlib endofunctor coalgebra. Restricting its
carrier to an invariant preserves every result and its domain of definition. -/
set_option autoImplicit false
namespace LEE.Component.PartialCoalgebra
open CategoryTheory
variable {I O E S T : Type}

abbrev Step (I O E : Type) :=
  _root_.Functor.Comp (ReaderT I Part) (_root_.Functor.Comp (Except E) (Prod O))

def bundle (p : Open I O E S) : Endofunctor.Coalgebra (ofTypeFunctor (Step I O E)) :=
  ⟨S,p⟩

abbrev Hom (p : Open I O E S) (q : Open I O E T) := Endofunctor.Coalgebra.Hom (bundle p) (bundle q)

def homOfCommutes {p : Open I O E S} {q : Open I O E T} (f : S → T) (h : Commutes f p q) :
    Hom p q where
  f := f
  h := funext fun s => funext fun i => (h s i).symm

theorem commutes_of_hom {p : Open I O E S} {q : Open I O E T} (f : Hom p q) :
    Commutes f.f p q := fun s i => congrFun (congrFun f.h.symm s) i

def Invariant (p : Open I O E S) (P : S → Prop) : Prop :=
  ∀ {s i o t}, P s → .ok (o,t) ∈ p s i → P t

theorem invariant_iff_history (p : Open I O E S) (P : S → Prop) :
    Invariant p P ↔ ∀ s inputs os t, P s → .ok (os,t) ∈ history p s inputs → P t := by
  constructor
  · intro closed _ _ _ _ initial ran
    exact history_invariant P closed initial ran
  · intro all s i o t initial ran
    apply all s [i] [o] t initial
    exact history_cons.mpr ⟨o,t,[],ran,Part.mem_some _,rfl⟩

private def certify {P : S → Prop} (out : Except E (O × S))
    (closed : ∀ {o t}, out = .ok (o,t) → P t) : Except E (O × Subtype P) :=
  match out with
  | .error e => .error e
  | .ok (o,t) => .ok (o,⟨t,closed rfl⟩)

private theorem erase_certify {P : S → Prop} (out : Except E (O × S)) (h) :
    mapState Subtype.val (certify (P := P) out h) = out := by
  cases out <;> rfl

/-- The same partial function on the invariant carrier. A defined rejection
stays defined and an undefined step stays undefined. -/
def restrict (p : Open I O E S) (P : S → Prop) (closed : Invariant p P) : Open I O E (Subtype P) :=
  fun s i => ⟨(p s.val i).Dom, fun d =>
    certify ((p s.val i).get d) (fun eq => closed s.property (eq ▸ Part.get_mem d))⟩

theorem inclusion_commutes (p : Open I O E S) (P : S → Prop) (closed : Invariant p P) :
    Commutes Subtype.val (restrict p P closed) p := by
  intro s i
  apply Part.ext'
  · rfl
  · intro _ _
    exact (erase_certify _ _).symm

def inclusion (p : Open I O E S) (P : S → Prop) (closed : Invariant p P) :
    Hom (restrict p P closed) p := homOfCommutes Subtype.val (inclusion_commutes p P closed)

end LEE.Component.PartialCoalgebra
