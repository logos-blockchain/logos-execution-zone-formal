import ComponentCore

/-! # Finite observations of a deterministic worklist

This graph describes an independent, instrumented execution of a closed family.
It also serves as a common language for comparing individual local scheduling steps.
-/
set_option autoImplicit false
namespace LEE.Component.Machine

variable {W O E Q F : Type}

inductive Move (W O E Q F : Type) where
  | fail (e : E)
  | done (final : F)
  | more (prefixTrace : Transcript W O) (next : Q)

abbrev Result (W O E F : Type) := Except E (Transcript W O × F)

def prepend (t : Transcript W O) : Result W O E F → Result W O E F
  | .error e => .error e
  | .ok (u, f) => .ok (⟨t.wire ++ u.wire, t.events ++ u.events⟩, f)

inductive Run (step : Q → Move W O E Q F) : Q → Result W O E F → Prop where
  | fail {q e} : step q = .fail e → Run step q (.error e)
  | done {q f} : step q = .done f → Run step q (.ok (⟨[], []⟩, f))
  | more {q t q' out} : step q = .more t q' → Run step q' out → Run step q (prepend t out)

private def advance (step : Q → Move W O E Q F) (x : Q × Transcript W O) :
    Part (Result W O E F ⊕ (Q × Transcript W O)) :=
  Part.some (match step x.1 with
    | .fail e => .inl (.error e)
    | .done f => .inl (.ok (x.2, f))
    | .more t q => .inr (q, ⟨x.2.wire ++ t.wire, x.2.events ++ t.events⟩))

def eval (step : Q → Move W O E Q F) (q : Q) : Part (Result W O E F) :=
  PartialIteration.iterate (advance step) (q, ⟨[], []⟩)

private theorem prepend_append (x y : Transcript W O) (out : Result W O E F) :
    prepend x (prepend y out) = prepend ⟨x.wire ++ y.wire, x.events ++ y.events⟩ out := by
  cases out with
  | error => rfl
  | ok p => obtain ⟨t, f⟩ := p; simp [prepend, List.append_assoc]

private theorem to_iteration {step : Q → Move W O E Q F} {q out} (run : Run step q out)
    (hist : Transcript W O) : Iteration (advance step) (q, hist) (prepend hist out) := by
  induction run generalizing hist with
  | fail eq => exact .stop (by simp [advance, eq, prepend])
  | done eq => exact .stop (by simp [advance, eq, prepend])
  | more eq _ ih =>
    rw [prepend_append]
    exact .next (by simp [advance, eq]) (ih _)

private theorem of_iteration {step : Q → Move W O E Q F} {x out}
    (it : Iteration (advance step) x out) : ∃ r, Run step x.1 r ∧ prepend x.2 r = out := by
  induction it with
  | @stop x out last =>
    cases h : step x.1 with
    | fail e => simp [advance, h] at last; exact ⟨_, .fail h, last.symm⟩
    | done f => simp [advance, h] at last; exact ⟨_, .done h, by simpa [prepend] using last.symm⟩
    | more t q => simp [advance, h] at last
  | @next x y out more _ ih =>
    cases h : step x.1 with
    | fail | done => simp [advance, h] at more
    | more t q =>
      simp [advance, h] at more
      subst y
      obtain ⟨r, run, hr⟩ := ih
      exact ⟨_, .more h run, (prepend_append _ _ r).trans hr⟩

theorem mem_eval_iff {step : Q → Move W O E Q F} {q out} :
    out ∈ eval step q ↔ Run step q out := by
  rw [eval, mem_fix_iff_iteration]
  constructor
  · intro it
    obtain ⟨r, run, rfl⟩ := of_iteration it
    cases r with
    | error => exact run
    | ok p => obtain ⟨t, f⟩ := p; exact run
  · intro run
    have it := to_iteration run ⟨[], []⟩
    cases out with
    | error => exact it
    | ok p => obtain ⟨t, f⟩ := p; exact it

/-- Translate only the work state and final cells. All observations and failures
survive the translation. -/
def Move.represent {V G : Type} (repr : Q → V) (final : F → G) :
    Move W O E Q F → Move W O E V G
  | .fail e => .fail e
  | .done f => .done (final f)
  | .more t q => .more t (repr q)

def mapFinal {G : Type} (final : F → G) : Result W O E F → Result W O E G
  | .error e => .error e
  | .ok (t, f) => .ok (t, final f)

private theorem map_prepend {G : Type} (final : F → G) (t : Transcript W O)
    (out : Result W O E F) :
    mapFinal final (prepend t out) = prepend t (mapFinal final out) := by
  cases out <;> rfl

theorem run_iff_of_steps {V G : Type} (source : Q → Move W O E Q F)
    (target : V → Move W O E V G) (repr : Q → V) (final : F → G) (valid : Q → Prop)
    (step_eq : ∀ q, valid q → target (repr q) = (source q).represent repr final)
    (preserve : ∀ {q t n}, valid q → source q = .more t n → valid n)
    {q out} (valid_q : valid q) :
    Run target (repr q) out ↔ ∃ x, Run source q x ∧ mapFinal final x = out := by
  constructor
  · intro targetRun
    generalize rep : repr q = v at targetRun
    induction targetRun generalizing q with
    | fail eq =>
      rw [← rep, step_eq _ valid_q] at eq
      cases h : source q <;> simp [h, Move.represent] at eq
      exact ⟨_, .fail h, congrArg Except.error eq⟩
    | done eq =>
      rw [← rep, step_eq _ valid_q] at eq
      cases h : source q <;> simp [h, Move.represent] at eq
      exact ⟨_, .done h, by rw [← eq]; rfl⟩
    | more eq _ ih =>
      rw [← rep, step_eq _ valid_q] at eq
      cases h : source q <;> simp [h, Move.represent] at eq
      obtain ⟨rfl, rfl⟩ := eq
      obtain ⟨x, run, rfl⟩ := ih (preserve valid_q h) rfl
      exact ⟨_, .more h run, map_prepend _ _ _⟩
  · rintro ⟨x, run, rfl⟩
    induction run with
    | fail eq => exact .fail (by rw [step_eq _ valid_q, eq]; rfl)
    | done eq => exact .done (by rw [step_eq _ valid_q, eq]; rfl)
    | more eq _ ih =>
      rw [map_prepend]
      exact .more (by rw [step_eq _ valid_q, eq]; rfl) (ih (preserve valid_q eq))

end LEE.Component.Machine
