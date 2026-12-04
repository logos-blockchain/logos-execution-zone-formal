import ComponentBehavior
import ComponentExamples
import ComponentOracle

/-! # Actor replacement by a state map and by bisimulation -/
set_option autoImplicit false
namespace LEE.Component.Examples.Callback.Counted

def CountedCell : Actor → Type
  | .p1 => Nat × Nat
  | .p0 => Bool
  | .v => Nat
  | .v2 => Unit

def forget : (a : Actor) → CountedCell a → Cell a
  | .p1 => Prod.fst
  | .p0 | .v | .v2 => id

def withCounter (count : Nat) (c : Whole.Cells Cell) : Whole.Cells CountedCell
  | .p1 => (c .p1, count)
  | .p0 => c .p0
  | .v => c .v
  | .v2 => c .v2

/-- Only p1 has extra state. Its ordinary handler still determines admission,
observations and ordered sends. Successful callbacks advance the counter. -/
def counted : Handlers Actor Message Nat Unit CountedCell
  | .p0 => handler .p0
  | .v => handler .v
  | .v2 => handler .v2
  | .p1 => fun (value, count) d =>
      match handler .p1 value d with
      | .error reason => .error reason
      | .ok (response, next) => .ok (response, (next, count + 1))

private theorem unchanged {E O S : Type} (out : Except E (O × S)) :
    out = Except.map (Prod.map id id) out := by cases out <;> rfl

def actorHom (a : Actor) : Mealy.Hom (counted a) (handler a) := Mealy.homOfStep (forget a) <| by
  intro s d
  cases a with
  | p0 | v | v2 => exact unchanged _
  | p1 =>
    obtain ⟨value, count⟩ := s
    cases step : handler .p1 value d with
    | error e => simp [counted, forget, step, Except.map]
    | ok pair => obtain ⟨r,u⟩ := pair; simp [counted, forget, step, Except.map]

theorem p1_hom_not_injective : ¬ Function.Injective (actorHom .p1).f := by
  intro inj
  have eq : (5, 0) = ((5, 1) : Nat × Nat) := inj (a₁ := (5,0)) (a₂ := (5,1)) rfl
  contradiction

/-- For every root and starting store, the complete instrumented execution
commutes with erasing the receiver's counter at any binary placement. -/
theorem all_roots (placement : Actor → Bool) :
    Commutes (mapCells forget) (Whole.execute placement counted) (Whole.execute placement handler) :=
  whole_hom placement counted handler actorHom

private def expectedFinal : Whole.Cells Cell
  | .p0 => true
  | .v => 4
  | .p1 => 7
  | .v2 => ()

/-- Run both concrete implementations. Every initial counter is a preimage of the
same original store. Both callbacks execute, so each final counter is its own
starting value plus two. The original and counted traces agree even on silent ticks. -/
theorem nested_oracle (count : Nat) :
    match Oracle.runAt handler initialCell root 12,
      Oracle.runAt counted (withCounter count initialCell) root 12 with
    | .finished originalTrace originalCells, .finished countedTrace countedCells =>
        originalTrace = countedTrace ∧
        countedTrace.filterMap id = expected.events.map Oracle.encodeActivation ∧
        originalCells = Oracle.cells expectedFinal ∧
        countedCells = Oracle.cells (withCounter (count + 2) expectedFinal)
    | _, _ => False := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> funext a <;> cases a <;> rfl

end LEE.Component.Examples.Callback.Counted

namespace LEE.Component.Examples.HiddenCycles

inductive Phase where | first | second | third

def advance : Phase → Phase
  | .first => .second
  | .second => .third
  | .third => .first

/-- Message 2 schedules two distinct leaves in order. Both implementations
report the payload and advance to their next hidden phase. -/
private def reply (d : Delivery Unit Nat) : Response Unit Nat Nat :=
  ⟨d.message, if d.message = 2 then [⟨(),0⟩, ⟨(),1⟩] else []⟩

def two : Handlers Unit Nat Nat Empty (fun _ => Bool) := fun _ s d => .ok (reply d, !s)
def three : Handlers Unit Nat Nat Empty (fun _ => Phase) := fun _ s d => .ok (reply d, advance s)

private def leaf : Delivery Unit Nat := stamp none ⟨(),0⟩

def leafTransaction {S : Type} (side : Unit → Bool) (h : Handlers Unit Nat Nat Empty (fun _ => S))
    (s t : S) : Prop :=
  .ok (⟨[], [(leaf,0)]⟩, fun _ => t) ∈ Whole.execute side h (fun _ => s) ⟨(),0⟩

private theorem leaf_completes {S : Type} (side : Unit → Bool) {h : Handlers Unit Nat Nat Empty (fun _ => S)}
    {s t : S} (fired : h () s leaf = .ok (⟨0,[]⟩, t)) : leafTransaction side h s t := by
  have write : Function.update (fun _ : Unit => s) () t = (fun _ => t) := by
    funext a; cases a; simp
  have step : Whole.step side h (Whole.start side (fun _ => s) ⟨(),0⟩) =
      .more ⟨[], [(leaf,0)]⟩ ⟨side (), [], fun _ => t⟩ := by
    simp [leaf, stamp] at fired
    simp [Whole.start, Whole.step, leaf, stamp, Whole.children, fired, write]
  exact Machine.mem_eval_iff.mpr (Machine.Run.more step (.done rfl))

/-- Every phase is reached by one or more successful leaf transactions from the
designated start, including a positive-length return to the initial phase. -/
theorem phases_reachable (side : Unit → Bool) :
    (∀ b, Relation.TransGen (leafTransaction side two) false b) ∧
    (∀ p, Relation.TransGen (leafTransaction side three) .first p) := by
  have flip : Relation.TransGen (leafTransaction side two) false true :=
    .single (leaf_completes side rfl)
  have second : Relation.TransGen (leafTransaction side three) .first .second :=
    .single (leaf_completes side rfl)
  have third : Relation.TransGen (leafTransaction side three) .first .third :=
    .tail second (leaf_completes side rfl)
  constructor
  · intro b; cases b
    · exact .tail flip (leaf_completes side rfl)
    · exact flip
  · intro p; cases p
    · exact .tail third (leaf_completes side rfl)
    · exact second
    · exact third

theorem behavioral_replacement (side : Unit → Bool) (c : Unit → Bool) (d : Unit → Phase)
    (r : Request Unit Nat) :
    Part.map (mapState (behaviorCells (normalizeTargets two))) (Whole.execute side two c r) =
      Part.map (mapState (behaviorCells (normalizeTargets three))) (Whole.execute side three d r) := by
  apply addressed_bisimilar_replacement
  intro a
  exact ⟨fun _ _ => True, fun _ _ _ _ => ⟨rfl, trivial⟩, trivial⟩

/-- A forward state map would make two advances on the three-cycle fix a phase.
A reverse state map would make three flips fix a Boolean. -/
theorem no_direct_hom : IsEmpty (Mealy.Hom (two ()) (three ())) ∧
    IsEmpty (Mealy.Hom (three ()) (two ())) := by
  constructor
  · refine ⟨fun f => ?_⟩
    have step (b : Bool) : advance (f.f b) = f.f (!b) :=
      congrArg Prod.snd (Except.ok.inj (Mealy.hom_step f b leaf))
    have twice : advance (advance (f.f false)) = f.f false :=
      (congrArg advance (step false)).trans (step true)
    cases eq : f.f false <;> rw [eq] at twice <;> cases twice
  · refine ⟨fun f => ?_⟩
    have step (p : Phase) : Bool.not (f.f p) = f.f (advance p) :=
      congrArg Prod.snd (Except.ok.inj (Mealy.hom_step f p leaf))
    have thrice : Bool.not (Bool.not (Bool.not (f.f .first))) = f.f .first :=
      ((congrArg (fun b => !(!b)) (step .first)).trans
        (congrArg Bool.not (step .second))).trans (step .third)
    cases eq : f.f Phase.first <;> rw [eq] at thrice <;> cases thrice

end LEE.Component.Examples.HiddenCycles
