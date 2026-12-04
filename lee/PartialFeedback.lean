import PartialIteration

/-! First-return feedback for the coproduct of input ports. A rejection is
a terminal result, a continuation names a feedback port, and a partial
transition may itself be undefined. -/
set_option autoImplicit false
namespace LEE.PartialIteration
variable {A B E U : Type}

def route : Except E (B ⊕ U) → Except E B ⊕ U
  | .error e => .inl (.error e)
  | .ok (.inl b) => .inl (.ok b)
  | .ok (.inr u) => .inr u

def offer : Except E B ⊕ U → Except E (B ⊕ U)
  | .inl (.error e) => .error e
  | .inl (.ok b) => .ok (.inl b)
  | .inr u => .ok (.inr u)

@[simp] theorem route_offer (r : Except E B ⊕ U) : route (offer r) = r := by
  cases r with
  | inl r => cases r <;> rfl
  | inr => rfl

def feedback (f : A ⊕ U → Part (Except E (B ⊕ U))) (a : A) : Part (Except E B) :=
  ((f (.inl a)).map route).bind
    (Sum.elim Part.some (iterate (fun u => (f (.inr u)).map route)))

/-- The external port selects the initial state of the feedback loop. -/
def ports (start : A → U) (step : U → Part (Except E B ⊕ U)) :
    A ⊕ U → Part (Except E (B ⊕ U)) := fun entry =>
  (step (entry.elim start id)).map offer

theorem feedback_ports (start : A → U) (step : U → Part (Except E B ⊕ U)) (a : A) :
    feedback (ports start step) a = iterate step (start a) := by
  have join (u : U) : Part.map route ((step u).map offer) = step u := by
    rw [Part.map_map]
    exact Part.map_id' route_offer _
  unfold feedback ports
  simp only [Sum.elim_inl,Sum.elim_inr,id_eq,join]
  exact (fixpoint step (start a)).symm

/-- Returning the same port through a swap gives the input back immediately
after one trip through the feedback edge (the trace yanking equation). -/
theorem feedback_swap (a : A) :
    feedback (E := E) (fun x : A ⊕ A => Part.some (.ok x.swap)) a = Part.some (.ok a) := by
  simp only [feedback,Sum.swap_inl,Part.map_some,route,Part.bind_some,Sum.elim_inr]
  rw [fixpoint]
  simp only [Sum.swap_inr,Part.bind_some,Sum.elim_inl]

end LEE.PartialIteration
