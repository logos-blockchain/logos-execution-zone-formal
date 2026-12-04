import ComponentAssociativity
import ComponentExamples

/-! # Returning to the innermost of two pending callers at the same leaf -/
set_option autoImplicit false
namespace LEE.Component.RoutedLEE.CallerExample
open LEE.Component.Examples.Callback

def place : Actor → Site
  | .p0 => .first
  | .v | .v2 => .middle
  | .p1 => .last

private abbrev Pkt := Packet Site Actor Message
private abbrev Event := Mark Site Actor Message Nat
private abbrev Stores := States place Message Cell
private def initialStores : Stores := fun k => initial place k initialCell
private def nestedPacket : Pkt := (.middle,.incoming (.call nested))
private def beforeNested (p : Pkt) := decide (p ≠ nestedPacket)
private def prefixMarks : List Event :=
  [.activation (stamp none root) 0, .crossing .first .middle (.call visit),
   .activation visit 3, .crossing .middle .last (.call first),
   .activation first 5, .crossing .last .middle (.call nested)]

private theorem two_ticks {X W F Q : Type} {tick : Q → Tick X W F Q} {q q' q'' : Q} {x : X} {p : W}
    (fire : tick q = .next (some x) q') (emit : tick q' = .yield p q'') :
    LocalRun tick q (.ok (⟨[x], some p⟩, q'')) := .next fire (.yield emit)

private theorem flat_turn {s : Stores} {k : Site} {i raw}
    (run : raw ∈ saturate (member place k) true (fun a => handler a.val) (s k).machine i) :
    mapState (Function.update s k) (finish place k (enter place (s k).callers i) raw) ∈
      flat place handler s (k,i) :=
  Part.mem_map _ (of_saturate place k (h := handler) (q := s k) run)

local macro "burstProof" : term => `(by
  apply (mem_saturate_iff ..).mpr
  exact two_ticks rfl rfl)

private def parked (s : Stores) (k : Site) (a : {a // member place k a = true})
    (v : Cell a.val) (stack : List (Task Actor Message)) (callers : List Site) : Stores :=
  Function.update s k ⟨⟨stack, Function.update (s k).machine.cells a v⟩, callers⟩

/-- Drive from fresh stores until last issues its nested call into middle.
Middle was already serving first. The actual nested burst returns to last
and restores first together with the older suspended scheduler work. -/
theorem nested_return_restores_caller :
    ∃ paused : Stores, ∃ resumed : State place .middle Message Cell,
      .ok (⟨prefixMarks, some nestedPacket⟩, paused) ∈
        Routing.drive beforeNested (flat place handler) initialStores (rootPacket place root) ∧
      (paused .middle).callers = [.first] ∧
      enter place (paused .middle).callers nestedPacket.2 = [.last,.first] ∧
      .ok (⟨[.activation nested 9, .crossing .middle .last .returned], some (.last,.incoming .returned)⟩,
          resumed) ∈ leaf place .middle handler (paused .middle) nestedPacket ∧
      resumed.callers = [.first] ∧ resumed.machine.stack = (paused .middle).machine.stack := by
  let fromRoot := parked initialStores .first ⟨.p0,rfl⟩ true [.awaitReturn] []
  let fromVisit := parked fromRoot .middle ⟨.v,rfl⟩ 4 [.awaitReturn, .issue second, .sendReturn] [.first]
  let paused := parked fromVisit .last ⟨.p1,rfl⟩ 6 [.awaitReturn, .sendReturn] [.middle]
  let m := (paused .middle).machine
  let resumedMachine : SideState (member place .middle) true Message Cell :=
    ⟨m.stack, Function.update m.cells ⟨.v2,rfl⟩ ()⟩
  exact ⟨paused, _, Routing.mem_drive_iff.mpr (.follow
    (flat_turn (s := initialStores) (k := .first) (i := .start root) burstProof) rfl
    (.follow (flat_turn (s := fromRoot) (k := .middle) (i := .incoming (.call visit)) burstProof) rfl
      (.leave (flat_turn (s := fromVisit) (k := .last) (i := .incoming (.call first)) burstProof) rfl))),
    rfl, rfl, of_saturate place .middle (h := handler) (q := paused .middle) (i := nestedPacket.2)
      (localOut := .ok (⟨[(nested,9)], some .returned⟩, resumedMachine)) burstProof,
    rfl, rfl⟩

end LEE.Component.RoutedLEE.CallerExample
