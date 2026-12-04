import ComponentAssociativity
import ComponentRoutedProjection
import ComponentExamples

/-! # Three-location callback and routing regressions -/
set_option autoImplicit false
namespace LEE.Component.RoutedLEE.Examples
open LEE.Component.Examples.Callback

def place : Actor → Site
  | .p0 | .v2 => .first
  | .v => .middle
  | .p1 => .last

def finalCell : (a : Actor) → Cell a
  | .p0 => true
  | .v => 4
  | .p1 => 7
  | .v2 => ()

/-- The first callback re-enters the root's location from the last location.
Its return to the last location precedes the return to the middle location. -/
def expectedMarks : List (Mark Site Actor Message Nat) :=
  [.activation (stamp none root) 0,
   .crossing .first .middle (.call visit), .activation visit 3,
   .crossing .middle .last (.call first), .activation first 5,
   .crossing .last .first (.call nested), .activation nested 9,
   .crossing .first .last .returned, .crossing .last .middle .returned,
   .crossing .middle .last (.call second), .activation second 6,
   .crossing .last .middle .returned, .crossing .middle .first .returned]

private theorem one_mark {q next : WholeK.State Site Actor Message Cell}
    {mark : Mark Site Actor Message Nat} {marks c}
    (step : WholeK.step place handler q = .more ⟨[],[mark]⟩ next)
    (tail : Machine.Run (WholeK.step place handler) next (.ok (⟨[],marks⟩,c))) :
    Machine.Run (WholeK.step place handler) q (.ok (⟨[],mark :: marks⟩,c)) :=
  .more step tail

theorem checked_whole :
    WholeK.execute place handler initialCell root = Part.some (.ok (⟨[],expectedMarks⟩, finalCell)) := by
  apply Part.eq_some_iff.mpr
  apply (Machine.mem_eval_iff (step := WholeK.step place handler)).mpr
  unfold expectedMarks
  repeat' apply one_mark rfl
  apply Machine.Run.done
  apply congrArg Machine.Move.done
  funext a
  cases a <;> rfl

def cutAB : Site → Bool
  | .first | .middle => false
  | .last => true

def cutBC : Site → Bool
  | .first => false
  | .middle | .last => true

theorem six_at_left_cut : cutWire cutAB expectedMarks =
    [(false, .call first), (true, .call nested), (false, .returned), (true, .returned),
     (false, .call second), (true, .returned)] := rfl

theorem four_at_right_cut : cutWire cutBC expectedMarks =
    [(false, .call visit), (true, .call nested), (false, .returned), (true, .returned)] := rfl

/-- The independent binary interpreter observes six moves at AB|C and four at
A|BC, with the same five activations and the same four updated cells. -/
theorem binary_cuts :
    Whole.execute (cutAB ∘ place) handler initialCell root =
      Part.some (.ok (⟨[(false, .call first), (true, .call nested), (false, .returned),
        (true, .returned), (false, .call second), (true, .returned)], expected.events⟩, finalCell)) ∧
    Whole.execute (cutBC ∘ place) handler initialCell root =
      Part.some (.ok (⟨[(false, .call visit), (true, .call nested), (false, .returned),
        (true, .returned)], expected.events⟩, finalCell)) := by
  constructor
  · rw [← project_whole, checked_whole, Part.map_some]
    rfl
  · rw [← project_whole, checked_whole, Part.map_some]
    rfl

def expectedGroup : Routing.Result (Packet Site Actor Message) (Mark Site Actor Message Nat)
    (Failure Unit) (States place Message Cell) :=
  .ok (⟨expectedMarks, none⟩, fun k => initial place k finalCell)

/-- Both actual join trees produce the exact interleaved transcript and return
with all local stacks and caller stacks empty at the four named final cells. -/
theorem both_bracketings :
    leftGrouped place handler (fun k => initial place k initialCell) (rootPacket place root) =
      Part.some expectedGroup ∧
    rightGrouped place handler (fun k => initial place k initialCell) (rootPacket place root) =
      Part.some expectedGroup := by
  constructor
  · rw [left_eq_whole, checked_whole, Part.map_some]
    rfl
  · rw [right_eq_whole, checked_whole, Part.map_some]
    rfl

private theorem missing_return (final : States place Message Cell) :
    .ok (⟨expectedMarks.eraseIdx 7, none⟩, final) ∉ Part.some expectedGroup := by
  intro accepted
  have eq := Except.ok.inj (Part.mem_some_iff.mp accepted)
  have wrong : 12 = 13 := congrArg (fun p => p.1.events.length) eq
  contradiction

/-- Omitting the return from the nested callee at A to the suspended caller
at C cannot be certified by either grouping, even with a different final state. -/
theorem nested_return_required (final : States place Message Cell) :
    let altered := Except.ok (Burst.mk (expectedMarks.eraseIdx 7) none, final)
    altered ∉ leftGrouped place handler (fun k => initial place k initialCell) (rootPacket place root) ∧
    altered ∉ rightGrouped place handler (fun k => initial place k initialCell) (rootPacket place root) := by
  rw [both_bracketings.1, both_bracketings.2]
  exact ⟨missing_return final, missing_return final⟩

namespace Bounce
open Routing

/-- The two actors live at the first and middle sites. The last site is empty. -/
def location : Bool → Site
  | false => .first
  | true => .middle

abbrev U (_ : Bool) := Unit
def bounce : Handlers Bool Unit Unit Empty U :=
  fun a _ _ => .ok (⟨(), [⟨!a, ()⟩]⟩, ())

abbrev Pkt := Packet Site Bool Unit
abbrev Event := Mark Site Bool Unit Unit
abbrev Local (k : Site) := State location k Unit U

def station (k : Site) : Network Pkt Event (Failure Empty) (Local k) :=
  ⟨fun i => decide (i.1 = k), leaf location k bounce⟩

def ping (b : Bool) : Delivery Bool Unit := ⟨some b, !b, ()⟩
def send (b : Bool) : Pkt := (location (!b), .incoming (.call (ping b)))

private inductive Admitted (b : Bool) (q : Local (location b)) : Pkt → Prop where
  | start : q.machine.stack = [] → Admitted b q (rootPacket location ⟨b, ()⟩)
  | incoming : Admitted b q (location b, .incoming (.call (ping (!b))))

private theorem local_fire (b : Bool) (d : Delivery Bool Unit) (home : d.target = b)
    (rest : List (Task Bool Unit)) (c : SideCells (member location (location b)) true U) :
    LocalRun (localTick (member location (location b)) true (fun a => bounce a.val))
      ⟨.issue d :: rest, c⟩ (.ok (⟨[(d,())], some (.call (ping b))⟩, ⟨.awaitReturn :: rest,c⟩)) := by
  have here : member location (location b) d.target = true := by simp [member, home]
  have there : member location (location b) (ping b).target ≠ true := by cases b <;> decide
  have next := localTick_issue_home (member location (location b)) true (fun a => bounce a.val) c d rest here
  have sendStep := localTick_issue_foreign (member location (location b)) true
    (fun a => bounce a.val) c (ping b) rest there
  have fires : localTick (member location (location b)) true (fun a => bounce a.val)
      ⟨.issue d :: rest, c⟩ = .next (some (d,())) ⟨.issue (ping b) :: rest,c⟩ := by
    simpa [bounce, home, ping, stamp] using next
  exact LocalRun.next fires (.yield sendStep)

private theorem leaf_sends {b : Bool} {q : Local (location b)} {pkt}
    (ok : Admitted b q pkt) :
    ∃ xs t, .ok (⟨xs,some (send b)⟩,t) ∈ leaf location (location b) bounce q pkt := by
  cases ok with
  | start empty =>
    have inside : member location (location b) b = true := by simp [member]
    have sat := (mem_saturate_iff (member location (location b)) true (fun a => bounce a.val)
      q.machine (.start ⟨b,()⟩) _).mpr (by
        simpa [acceptInput, empty, inside] using local_fire b (stamp none ⟨b,()⟩) rfl [] q.machine.cells)
    exact ⟨_, _, of_saturate location (location b) (h := bounce) (q := q) sat⟩
  | incoming =>
    have here : member location (location b) (ping (!b)).target = true := by simp [member,ping]
    have separate : location (!b) ≠ location b := by cases b <;> decide
    have sat := (mem_saturate_iff (member location (location b)) true (fun a => bounce a.val)
      q.machine (.incoming (.call (ping (!b)))) _).mpr (by
        simpa [acceptInput, here, ping, separate, member] using
          local_fire b (ping (!b)) (by simp [ping]) (.sendReturn :: q.machine.stack) q.machine.cells)
    exact ⟨_, _, of_saturate location (location b) (h := bounce) (q := q) sat⟩

private abbrev pair := (station .first).dispatch (station .middle)
private def own (q : Local .first × Local .middle) : (b : Bool) → Local (location b)
  | false => q.1
  | true => q.2

private theorem pair_sends {q : Local .first × Local .middle} {i b}
    (ok : Admitted b (own q b) i) :
    ∃ xs t, .ok (⟨xs,some (send b)⟩,t) ∈ pair.run q i := by
  have target : i.1 = location b := by cases ok <;> rfl
  obtain ⟨xs,t,step⟩ := leaf_sends ok
  cases b with
  | false =>
    refine ⟨xs, (t,q.2), ?_⟩
    simpa [pair, Network.dispatch, station, target, location, mapState, Except.map] using
      Part.mem_map (mapState (fun v : Local .first => (v,q.2))) step
  | true =>
    refine ⟨xs, (q.1,t), ?_⟩
    simpa [pair, Network.dispatch, station, target, location, mapState, Except.map] using
      Part.mem_map (mapState (fun v : Local .middle => (q.1,v))) step

private theorem no_pair_run {q i out} (run : Run pair.owns pair.run q i out) :
    ∀ b, ¬ Admitted b (own q b) i := by
  induction run with
  | reject step | finish step =>
    intro b ok
    obtain ⟨_,_,sent⟩ := pair_sends ok
    cases Part.mem_unique step sent
  | @leave q i xs j t step outside =>
    intro b ok
    obtain ⟨_,_,sent⟩ := pair_sends ok
    obtain rfl : j = send b := Option.some.inj (congrArg (fun x => x.1.next) (Except.ok.inj (Part.mem_unique step sent)))
    cases b <;> contradiction
  | @follow q i xs j t out step _ _ ih =>
    intro b ok
    obtain ⟨_,_,sent⟩ := pair_sends ok
    obtain rfl : j = send b := Option.some.inj (congrArg (fun x => x.1.next) (Except.ok.inj (Part.mem_unique step sent)))
    apply ih (!b)
    cases b <;> exact .incoming

def startStores : States location Unit U := fun k => initial location k (fun _ => ())
def startPacket : Pkt := rootPacket location ⟨false, ()⟩

/-- The actual joined AB component has no first outward burst, because its
two LEE leaves keep calling one another. The outermost driver never reaches C. -/
theorem inner_AB_undefined :
    ((station .first).join (station .middle)).run (startStores .first, startStores .middle) startPacket =
      Part.none := by
  apply Part.ext
  intro out
  constructor
  · intro finite
    exact False.elim (no_pair_run (mem_drive_iff.mp finite) false (.start rfl))
  · simp

private theorem no_first_step {I O E S : Type} {keep : I → Bool} {p : Node I O E S} {s i}
    (absent : p s i = Part.none) : drive keep p s i = Part.none := by
  apply Part.ext
  intro out
  constructor
  · intro finite
    cases mem_drive_iff.mp finite with
    | reject step | finish step | leave step _ | follow step _ _ => simp [absent] at step
  · simp

/-- AB's missing first burst makes the full left hierarchy undefined.
The right hierarchy has the same domain even though A is now outside BC. -/
theorem both_undefined :
    leftGrouped location bounce startStores startPacket = Part.none ∧
      rightGrouped location bounce startStores startPacket = Part.none := by
  let ab := (station .first).join (station .middle)
  let st := ((startStores .first, startStores .middle), startStores .last)
  have noTurn : (ab.dispatch (station .last)).run st startPacket = Part.none := by
    change Part.map (mapState (fun v => (v, startStores .last)))
      (ab.run (startStores .first, startStores .middle) startPacket) = Part.none
    rw [show ab.run _ _ = Part.none from inner_AB_undefined, Part.map_none]
  have noRoot : (ab.join (station .last)).run st startPacket = Part.none := no_first_step noTurn
  have left : leftGrouped location bounce startStores startPacket = Part.none := by
    change Part.map _ ((ab.join (station .last)).run st startPacket) = Part.none
    rw [noRoot, Part.map_none]
  exact ⟨left, three_way_assoc location bounce ▸ left⟩

end Bounce
end LEE.Component.RoutedLEE.Examples
