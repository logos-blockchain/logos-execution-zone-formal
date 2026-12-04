/-! # Finite observations and bisimulations of deterministic Mealy components -/
set_option autoImplicit false
namespace LEE.Actor

abbrev StepF (Input Output Err X : Type) := Input → Except Err (Output × X)
abbrev Coalgebra (Input Output Err S : Type) := S → StepF Input Output Err S

section Behavior
variable {I O E S T : Type}

/-- Lifting a relation on successor states through the response functor. -/
def Match (R : S → T → Prop) : Except E (O × S) → Except E (O × T) → Prop
  | .error e, .error e' => e = e'
  | .ok a, .ok b => a.1 = b.1 ∧ R a.2 b.2
  | _, _ => False

def Bisimulation (c : Coalgebra I O E S) (d : Coalgebra I O E T) (R : S → T → Prop) : Prop :=
  ∀ s t, R s t → ∀ i, Match R (c s i) (d t i)

def Bisimilar (c : Coalgebra I O E S) (d : Coalgebra I O E T) (s : S) (t : T) : Prop :=
  ∃ R, Bisimulation c d R ∧ R s t

/-- A caller observes each response up to and including the first rejection. -/
def observe (c : Coalgebra I O E S) (s : S) : List I → List (Except E O)
  | [] => []
  | i :: rest =>
    match c s i with
    | .error e => [.error e]
    | .ok (o, next) => .ok o :: observe c next rest

theorem bisimilar_iff_observations {c : Coalgebra I O E S} {d : Coalgebra I O E T} {s : S} {t : T} :
    Bisimilar c d s t ↔ ∀ inputs, observe c s inputs = observe d t inputs := by
  constructor
  · rintro ⟨R, bisim, related⟩ inputs
    induction inputs generalizing s t with
    | nil => rfl
    | cons i rest ih =>
      have matched := bisim s t related i
      cases hc : c s i with
      | error e =>
        cases hd : d t i <;> simp_all [Match, observe]
      | ok a =>
        obtain ⟨o, s'⟩ := a
        cases hd : d t i with
        | error e => simp [hc, hd, Match] at matched
        | ok b =>
          obtain ⟨o', t'⟩ := b
          obtain ⟨same, again⟩ : o = o' ∧ R s' t' := by simpa [hc, hd, Match] using matched
          simp [observe, hc, hd, same, ih again]
  · intro words
    refine ⟨fun a b => ∀ w, observe c a w = observe d b w, ?_, words⟩
    intro a b related i
    have head := related [i]
    cases hc : c a i with
    | error e =>
      cases hd : d b i <;> simp_all [Match, observe]
    | ok first =>
      obtain ⟨o, s'⟩ := first
      cases hd : d b i with
      | error e => simp [observe, hc, hd] at head
      | ok second =>
        obtain ⟨o', t'⟩ := second
        refine ⟨by simpa [observe, hc, hd] using head, ?_⟩
        intro rest
        have seq := related (i :: rest)
        exact (List.cons.inj (by simpa only [observe, hc, hd] using seq)).2
end Behavior

end LEE.Actor
