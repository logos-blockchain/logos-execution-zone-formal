import PartialIteration

/-! # Eliminating one of two mutually recursive partial transitions

Starting in the right state space, follow its transitions up to the first
result or left state. A left transition uses this partial computation when
it enters the right state space. Iterating the resulting left transition
then accounts for arbitrarily many switches. -/
set_option autoImplicit false
namespace LEE.PartialIteration

variable {X Y R : Type*}

private def reassociate : R ⊕ (X ⊕ Y) → (R ⊕ X) ⊕ Y
  | .inl r => .inl (.inl r)
  | .inr (.inl x) => .inl (.inr x)
  | .inr (.inr y) => .inr y

/-- The first exit from the right subsystem, either a result or a left state. -/
def exitRight (g : Y → Part (R ⊕ (X ⊕ Y))) : Y → Part (R ⊕ X) :=
  iterate (fun y => (g y).map reassociate)

/-- One left turn followed by right turns until the next left turn or result. -/
def eliminateRight (f : X → Part (R ⊕ (X ⊕ Y))) (g : Y → Part (R ⊕ (X ⊕ Y)))
    (x : X) : Part (R ⊕ X) :=
  (f x).bind (fun z => Sum.elim Part.some (exitRight g) (reassociate z))

private def liftLeft : R ⊕ X → R ⊕ (X ⊕ Y) := Sum.map id Sum.inl

/-- The inner loop works on the joint state space but continues only to a
right state. A left restart is one of its terminal values. -/
private def inner (f : X → Part (R ⊕ (X ⊕ Y))) (g : Y → Part (R ⊕ (X ⊕ Y)))
    (q : X ⊕ Y) : Part ((R ⊕ X) ⊕ (X ⊕ Y)) :=
  ((Sum.elim f g q).map reassociate).map (Sum.map id Sum.inr)

private theorem from_right (f : X → Part (R ⊕ (X ⊕ Y))) (g : Y → Part (R ⊕ (X ⊕ Y)))
    (y : Y) : iterate (inner f g) (.inr y) = exitRight g y :=
  uniformity _ _ Sum.inr (fun _ => rfl) y

private theorem from_left (f : X → Part (R ⊕ (X ⊕ Y))) (g : Y → Part (R ⊕ (X ⊕ Y)))
    (x : X) : iterate (inner f g) (.inl x) = eliminateRight f g x := by
  rw [fixpoint]
  simp only [inner,Sum.elim_inl,Part.bind_map,eliminateRight]
  congr 1
  funext z
  cases z with
  | inl => rfl
  | inr state =>
    cases state with
    | inl => rfl
    | inr y => exact from_right f g y

/-- Bekič's identity as equality of partial functions on both starting
states. An undefined right block or infinite sequence of left blocks keeps
the corresponding common execution undefined. -/
theorem bekic (f : X → Part (R ⊕ (X ⊕ Y))) (g : Y → Part (R ⊕ (X ⊕ Y))) :
    iterate (Sum.elim f g) = Sum.elim (iterate (eliminateRight f g))
      (fun y => (exitRight g y).bind (Sum.elim Part.some (iterate (eliminateRight f g)))) := by
  let stage := postStep (inner f g) (fun b => Part.some (liftLeft (Y := Y) b))
  have restore (q : X ⊕ Y) : (stage q).map flatten = Sum.elim f g q := by
    simp only [stage,postStep,inner,Part.bind_map,Part.map_bind]
    conv_rhs => rw [← Part.bind_some_right (Sum.elim f g q)]
    congr 1
    funext z
    rcases z with r | (x | y) <;> rfl
  have blocks (q : X ⊕ Y) : iterate stage q = (iterate (inner f g) q).map liftLeft := by
    rw [← Part.bind_some_eq_map, naturality]
  have joint (q : X ⊕ Y) : iterate (Sum.elim f g) q = iterate (iterate stage) q := by
    rw [codiagonal]
    exact congrFun (congrArg iterate (funext restore).symm) q
  have left (x : X) : iterate (iterate stage) (.inl x) = iterate (eliminateRight f g) x := by
    apply uniformity _ _ Sum.inl
    intro q
    rw [blocks,from_left]
    rfl
  funext q
  cases q with
  | inl x => exact (joint _).trans (left x)
  | inr y =>
    rw [joint,fixpoint,blocks,from_right,Part.bind_map]
    change (exitRight g y).bind _ = (exitRight g y).bind _
    congr 1
    funext b
    cases b with
    | inl => rfl
    | inr x => exact left x

/-- In an alternating protocol a right turn always exits immediately to a
result or a left state. A paired left step may therefore run one right turn. -/
def paired (f : X → Part (R ⊕ Y)) (g : Y → Part (R ⊕ X)) (x : X) : Part (R ⊕ X) :=
  (f x).bind (Sum.elim (fun r => Part.some (.inl r)) g)

def alternating (f : X → Part (R ⊕ Y)) (g : Y → Part (R ⊕ X)) :
    X ⊕ Y → Part (R ⊕ (X ⊕ Y)) :=
  Sum.elim (fun x => (f x).map (Sum.map id Sum.inr)) (fun y => (g y).map (Sum.map id Sum.inl))

theorem alternating_pairs (f : X → Part (R ⊕ Y)) (g : Y → Part (R ⊕ X)) :
    iterate (alternating f g) = Sum.elim (iterate (paired f g))
      (fun y => (g y).bind (Sum.elim Part.some (iterate (paired f g)))) := by
  let first := fun x => (f x).map (Sum.map id (Sum.inr : Y → X ⊕ Y))
  let second := fun y => (g y).map (Sum.map id (Sum.inl : X → X ⊕ Y))
  have exits (y : Y) : exitRight second y = g y := by
    unfold exitRight
    rw [fixpoint]
    simp only [second,Part.bind_map]
    conv_rhs => rw [← Part.bind_some_right (g y)]
    congr 1; funext z; cases z <;> rfl
  have pairs : eliminateRight first second = paired f g := by
    funext x
    simp only [eliminateRight,first,Part.bind_map,paired]
    congr 1; funext z; cases z with
    | inl => rfl
    | inr y => exact exits y
  change iterate (Sum.elim first second) = _
  rw [bekic,pairs,funext exits]

end LEE.PartialIteration
