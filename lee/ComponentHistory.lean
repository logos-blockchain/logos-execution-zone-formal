import ComponentMorphism

/-! Finite input histories for partial components. An output may itself be a
transaction rejection. Such a receipt has a successor and the next input runs
there. An undefined component step makes the entire observation undefined. -/
set_option autoImplicit false
namespace LEE.Component

variable {I O E S T : Type}

def history (p : Open I O E S) : Open (List I) (List O) E S := fun s attempts =>
  match attempts with
  | [] => Part.some (.ok ([],s))
  | i :: rest => (p s i).bind fun
    | .error e => Part.some (.error e)
    | .ok (o,t) => (history p t rest).map (Except.map (Prod.map (List.cons o) id))

/-- A component homomorphism preserves the ordered outputs and commutes with the
final state for arbitrary lists, including histories that fail or diverge. -/
theorem Commutes.history {f : S → T} {p : Open I O E S} {q : Open I O E T}
    (hom : Commutes f p q) : Commutes f (history p) (history q) := by
  intro s inputs
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [LEE.Component.history]
    rw [hom s i,Part.bind_map,Part.map_bind]
    congr 1
    funext result
    cases result with
    | error => rfl
    | ok pair =>
      obtain ⟨o,t⟩ := pair
      change Part.map _ (LEE.Component.history q (f t) rest) =
        Part.map _ (Part.map _ (LEE.Component.history p t rest))
      rw [ih,Part.map_map,Part.map_map]
      congr 1
      funext r
      cases r <;> rfl

theorem history_cons {p : Open I O E S} {s t i rest os} :
    .ok (os,t) ∈ history p s (i::rest) ↔ ∃ o u tail, .ok (o,u) ∈ p s i ∧
      .ok (tail,t) ∈ history p u rest ∧ os = o :: tail := by
  simp only [history,Part.mem_bind_iff]
  constructor
  · rintro ⟨out,first,last⟩
    cases out with
    | error => simp at last
    | ok pair =>
      obtain ⟨o,u⟩ := pair
      obtain ⟨r,run,eq⟩ := (Part.mem_map_iff _).mp last
      cases r with
      | error => contradiction
      | ok pair =>
        obtain ⟨tail,v⟩ := pair
        cases eq
        exact ⟨o,u,tail,first,run,rfl⟩
  · rintro ⟨o,u,tail,first,last,rfl⟩
    exact ⟨_,first,Part.mem_map _ last⟩

theorem history_invariant {p : Open I O E S} (P : S → Prop)
    (preserved : ∀ {s i o t}, P s → .ok (o,t) ∈ p s i → P t) {s inputs outputs t}
    (initial : P s) (ran : .ok (outputs,t) ∈ history p s inputs) : P t := by
  induction inputs generalizing s outputs with
  | nil =>
    obtain rfl : s = t := congrArg Prod.snd (Except.ok.inj (Part.mem_some_iff.mp ran).symm)
    exact initial
  | cons i rest ih =>
    obtain ⟨_,_,_,step,more,_⟩ := history_cons.mp ran
    exact ih (preserved initial step) more

end LEE.Component
