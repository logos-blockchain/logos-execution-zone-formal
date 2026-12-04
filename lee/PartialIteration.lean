import Mathlib.Data.PFun

/-! # First return of a partial transition

All evaluators use Mathlib's first-return operation. The four iteration laws
compare partial functions, so undefined transitions, infinite continuation
chains and undefined result continuations are included. -/
set_option autoImplicit false
namespace LEE.PartialIteration

abbrev iterate {Q R : Type*} (step : Q → Part (R ⊕ Q)) : Q → Part R := PFun.fix step

end LEE.PartialIteration

namespace LEE.Component
/-- Finite graph of Mathlib's deterministic first-return operation. It has
no derivation for an infinite chain of continuations or an undefined step. -/
inductive Iteration {Q R : Type*} (step : Q → Part (R ⊕ Q)) : Q → R → Prop where
  | stop {q r} : Sum.inl r ∈ step q → Iteration step q r
  | next {q q' r} : Sum.inr q' ∈ step q → Iteration step q' r → Iteration step q r

theorem mem_fix_iff_iteration {Q R : Type*} {step : Q → Part (R ⊕ Q)} {q r} :
    r ∈ PFun.fix step q ↔ Iteration step q r := by
  constructor
  · intro h
    exact PFun.fixInduction' (C := fun x => Iteration step x r) h
      (fun _ last => .stop last) (fun _ _ _ more ih => .next more ih)
  · intro h
    induction h with
    | stop last => exact PFun.mem_fix_iff.mpr (.inl last)
    | next more _ ih => exact PFun.mem_fix_iff.mpr (.inr ⟨_, more, ih⟩)

/-- Transport Mathlib's first-return fixed point when a single step commutes
with the maps of states and results. Neither map needs to be invertible. -/
theorem fix_commutes {X Y R U : Type*} (src : X → Part (R ⊕ X)) (dst : Y → Part (U ⊕ Y))
    (state : X → Y) (result : R → U)
    (step : ∀ x, dst (state x) = Part.map (Sum.map result state) (src x)) (x : X) :
    PFun.fix dst (state x) = Part.map result (PFun.fix src x) := by
  have forward {q r} (run : Iteration src q r) : Iteration dst (state q) (result r) := by
    induction run with
    | stop last => exact .stop (step _ ▸ Part.mem_map (Sum.map result state) last)
    | next more _ ih => exact .next (step _ ▸ Part.mem_map (Sum.map result state) more) ih
  have backward {q u} (run : Iteration dst q u) :
      ∀ x, state x = q → ∃ r, Iteration src x r ∧ result r = u := by
    induction run with
    | stop last =>
      rintro x rfl
      rw [step] at last
      obtain ⟨out, mem, eq⟩ := (Part.mem_map_iff _).mp last
      cases out with
      | inl r => exact ⟨r, .stop mem, Sum.inl.inj eq⟩
      | inr => contradiction
    | next more _ ih =>
      rintro x rfl
      rw [step] at more
      obtain ⟨out, mem, eq⟩ := (Part.mem_map_iff _).mp more
      cases out with
      | inl => contradiction
      | inr y =>
        obtain ⟨r, rest, done⟩ := ih y (Sum.inr.inj eq)
        exact ⟨r, .next mem rest, done⟩
  apply Part.ext
  intro u
  simp only [Part.mem_map_iff, mem_fix_iff_iteration]
  exact ⟨fun run => backward run x rfl, fun ⟨_, run, eq⟩ => eq ▸ forward run⟩

end LEE.Component

namespace LEE.PartialIteration
open Component (Iteration mem_fix_iff_iteration)
variable {Q R U T : Type*}

/-- One unfolding either returns the terminal value or continues with the
same iteration at its successor. -/
theorem fixpoint (f : Q → Part (R ⊕ Q)) (q : Q) :
    iterate f q = (f q).bind (Sum.elim Part.some (iterate f)) := by
  apply Part.ext
  intro r
  rw [PFun.mem_fix_iff,Part.mem_bind_iff]
  constructor
  · rintro (done | ⟨next,more,tail⟩)
    · exact ⟨.inl r,done,Part.mem_some _⟩
    · exact ⟨.inr next,more,tail⟩
  · rintro ⟨out,step,hit⟩
    cases out with
    | inl val => change r ∈ Part.some val at hit; cases Part.mem_some_iff.mp hit; exact .inl step
    | inr next => exact .inr ⟨next,step,hit⟩

/-- Kleisli composition on the result branch. The postprocessor can itself
be undefined even after the original iteration has returned. -/
def postStep (f : Q → Part (R ⊕ Q)) (k : R → Part U) (q : Q) : Part (U ⊕ Q) :=
  (f q).bind (Sum.elim (fun r => (k r).map Sum.inl) (fun next => Part.some (.inr next)))

private theorem post_stop {f : Q → Part (R ⊕ Q)} {k : R → Part U} {q u} :
    Sum.inl u ∈ postStep f k q ↔ ∃ r, Sum.inl r ∈ f q ∧ u ∈ k r := by
  constructor
  · rintro hit
    obtain ⟨out,step,post⟩ := Part.mem_bind_iff.mp hit
    cases out with
    | inl r =>
      obtain ⟨x,done,eq⟩ := (Part.mem_map_iff _).mp post
      cases eq; exact ⟨r,step,done⟩
    | inr =>
      cases Part.mem_some_iff.mp post
  · rintro ⟨r,step,hit⟩
    exact Part.mem_bind_iff.mpr ⟨.inl r,step,Part.mem_map Sum.inl hit⟩

private theorem post_next {f : Q → Part (R ⊕ Q)} {k : R → Part U} {q n} :
    Sum.inr n ∈ postStep f k q ↔ Sum.inr n ∈ f q := by
  constructor
  · intro hit
    obtain ⟨out,step,post⟩ := Part.mem_bind_iff.mp hit
    cases out with
    | inl r =>
      obtain ⟨_,_,bad⟩ := (Part.mem_map_iff _).mp post
      cases bad
    | inr =>
      cases Part.mem_some_iff.mp post
      exact step
  · intro step
    exact Part.mem_bind_iff.mpr ⟨.inr n,step,Part.mem_some _⟩

theorem naturality (f : Q → Part (R ⊕ Q)) (k : R → Part U) (q : Q) :
    (iterate f q).bind k = iterate (postStep f k) q := by
  apply Part.ext
  intro u
  simp only [Part.mem_bind_iff,mem_fix_iff_iteration,iterate]
  constructor
  · rintro ⟨r,run,hit⟩
    induction run with
    | stop last => exact .stop (post_stop.mpr ⟨_,last,hit⟩)
    | next more _ ih => exact .next (post_next.mpr more) (ih hit)
  · intro run
    induction run with
    | stop last =>
      obtain ⟨r,result,hit⟩ := post_stop.mp last
      exact ⟨r,.stop result,hit⟩
    | next more _ ih =>
      obtain ⟨r,tail,hit⟩ := ih
      exact ⟨r,.next (post_next.mp more) tail,hit⟩

/-- Uniformity for a total change of continuation state. Every shaped
transition, including an undefined one, must be preserved by that change. -/
theorem uniformity (f : Q → Part (R ⊕ Q)) (g : T → Part (R ⊕ T)) (h : Q → T)
    (commutes : ∀ q, g (h q) = (f q).map (Sum.map id h)) (q : Q) :
    iterate g (h q) = iterate f q := by
  simpa using Component.fix_commutes f g h id commutes q

/-- Both inner and outer continuation tags restart the same state space. -/
def flatten : (R ⊕ Q) ⊕ Q → R ⊕ Q := Sum.elim id Sum.inr

private def Follow (f : Q → Part ((R ⊕ Q) ⊕ Q)) (r : R) : R ⊕ Q → Prop
  | .inl value => value = r
  | .inr next => Iteration (fun s => (f s).map flatten) next r

private theorem splice {f : Q → Part ((R ⊕ Q) ⊕ Q)} {q out}
    (inner : Iteration f q out) (r : R)
    (tail : Follow f r out) :
    Iteration (fun s => (f s).map flatten) q r := by
  induction inner with
  | @stop _ z edge =>
    cases z with
    | inl val => change val = r at tail; cases tail; exact .stop (Part.mem_map flatten edge)
    | inr n => exact .next (Part.mem_map flatten edge) tail
  | next edge _ ih => exact .next (Part.mem_map flatten edge) (ih tail)

/-- Two nested partial first-return loops equal one loop with both kinds of
restart folded together. Neither loop has a termination hypothesis. -/
theorem codiagonal (f : Q → Part ((R ⊕ Q) ⊕ Q)) (q : Q) :
    iterate (iterate f) q = iterate (fun s => (f s).map flatten) q := by
  apply Part.ext
  intro r
  constructor
  · intro hit
    apply mem_fix_iff_iteration.mpr
    replace hit := mem_fix_iff_iteration.mp hit
    induction hit with
    | stop last => exact splice (mem_fix_iff_iteration.mp last) _ rfl
    | next more _ ih => exact splice (mem_fix_iff_iteration.mp more) _ ih
  · intro hit
    replace hit := mem_fix_iff_iteration.mp hit
    induction hit with
    | stop last =>
      obtain ⟨out,step,eq⟩ := (Part.mem_map_iff _).mp last
      cases out with
      | inl ret =>
        cases eq
        exact PFun.fix_stop (PFun.fix_stop step)
      | inr => cases eq
    | next more _ ih =>
      obtain ⟨out,step,eq⟩ := (Part.mem_map_iff _).mp more
      cases out with
      | inl ret =>
        cases eq
        exact PFun.mem_fix_iff.mpr (.inr ⟨_,PFun.fix_stop step,ih⟩)
      | inr n =>
        cases eq
        have same : iterate f _ = iterate f _ := PFun.fix_fwd_eq step
        rw [fixpoint (iterate f),same,← fixpoint (iterate f)]
        exact ih

end LEE.PartialIteration
