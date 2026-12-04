import ComponentClosed

/-! # Which handler inputs dispatch can observe

The full Mealy input alphabet contains a target field independent of the chosen
handler. Whole-family execution selects the handler using that very field.
-/
set_option autoImplicit false
namespace LEE.Component

variable {A M O E : Type} {S : A → Type}

/-- Give the component for actor `a` its own address even if a standalone test
supplies another target. The sender and message supplied by the test are retained. -/
def normalizeTargets (h : Handlers A M O E S) : Handlers A M O E S :=
  fun a s d => h a s {d with target := a}

theorem whole_eq_of_addressed [DecidableEq A] (side : A → Bool) (h g : Handlers A M O E S)
    (agree : ∀ (d : Delivery A M) (s : S d.target), h d.target s d = g d.target s d) :
    Whole.execute side h = Whole.execute side g := by
  have step : Whole.step side h = Whole.step side g := by
    funext q
    obtain ⟨owner, agenda, c⟩ := q
    cases agenda with
    | nil => rfl
    | cons a rest =>
      cases a with
      | issue d => simp only [Whole.step, agree]
      | returnToCaller => rfl
  funext c r
  simp only [Whole.execute, step]

theorem whole_normalizeTargets [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S) :
    Whole.execute side (normalizeTargets h) = Whole.execute side h :=
  whole_eq_of_addressed side _ _ fun _ _ => rfl

theorem close_eq_of_addressed [DecidableEq A] (h g : Handlers A M O E S)
    (agree : ∀ (d : Delivery A M) (s : S d.target), h d.target s d = g d.target s d) :
    close h = close g := by
  funext c r
  let side : A → Bool := fun _ => false
  rw [close_eq_whole side h, close_eq_whole side g, whole_eq_of_addressed side h g agree]

namespace Misaddressed

private def children (a : Bool) : List (Request Bool Unit) := if a then [] else [⟨true, ()⟩]

def reportsFalse : Handlers Bool Unit Bool Empty (fun _ => Nat) :=
  fun a s _ => .ok (⟨false, children a⟩, s + 1)

def reportsWrongTarget : Handlers Bool Unit Bool Empty (fun _ => Nat) :=
  fun a s d => .ok (⟨d.target != a, children a⟩, s + 1)

/-- Every store and root gives the same exact wire, ordered activations,
post-state and definedness, for every placement of the two actors. -/
theorem whole_equal (side : Bool → Bool) :
    Whole.execute side reportsFalse = Whole.execute side reportsWrongTarget := by
  apply whole_eq_of_addressed
  intro d s
  simp [reportsFalse, reportsWrongTarget]

/-- A standalone test of the actor at false can supply a delivery addressed
to true. The first observation already separates their unrestricted behaviors. -/
theorem behavior_ne (s : Nat) :
    Mealy.behavior (reportsFalse false) s ≠ Mealy.behavior (reportsWrongTarget false) s := by
  intro same
  have first := congrArg (@QPF.Cofix.dest _ (Mealy.stepQPF _ _ _)) same
  rw [Mealy.dest_behavior, Mealy.dest_behavior] at first
  have test := congrFun first (⟨none, true, ()⟩ : Delivery Bool Unit)
  let observation : Except Empty (Response Bool Unit Bool ×
      Mealy.Behavior (Delivery Bool Unit) (Response Bool Unit Bool) Empty) → Bool
    | .error e => nomatch e
    | .ok (r, _) => r.observation
  have difference : false = true := congrArg observation test
  contradiction

/-- A root at false reaches both actors and increments their separate cells.
The shared trace contains a genuine cross-side call and its matching return. -/
theorem root_calls_both (c : Bool → Nat) :
    let root : Request Bool Unit := ⟨false, ()⟩
    let child : Delivery Bool Unit := ⟨some false, true, ()⟩
    .ok (⟨[(false, .call child), (true, .returned)],
          [(stamp none root, false), (child, false)]⟩, fun a => c a + 1) ∈
      Whole.execute id reportsFalse c root := by
  dsimp only
  apply (Machine.mem_eval_iff (step := Whole.step id reportsFalse)
    (q := Whole.start id c ⟨false, ()⟩)).mpr
  let after := Function.update (Function.update c false (c false + 1)) true (c true + 1)
  have final : (fun a => c a + 1) = after := by funext a; cases a <;> rfl
  rw [final]
  let root : Request Bool Unit := ⟨false, ()⟩
  let child : Delivery Bool Unit := ⟨some false, true, ()⟩
  let first := Function.update c false (c false + 1)
  have done : Machine.Run (Whole.step id reportsFalse) ⟨false, [], after⟩
      (.ok (⟨[], []⟩, after)) := .done rfl
  have returned := Machine.Run.more (t := ⟨[(true, Port.returned)], []⟩)
    (q := ⟨true, [.returnToCaller], after⟩) (by rfl) done
  have fired := Machine.Run.more (t := ⟨[], [(child, false)]⟩)
    (q := ⟨true, [.issue child, .returnToCaller], first⟩) (by rfl) returned
  have crossed := Machine.Run.more (t := ⟨[(false, Port.call child)], []⟩)
    (q := ⟨false, [.issue child], first⟩) (by rfl) fired
  exact Machine.Run.more (step := Whole.step id reportsFalse) (q := Whole.start id c root)
    (t := ⟨[], [(stamp none root, false)]⟩) (by rfl) crossed

end Misaddressed
end LEE.Component
