import ComponentRoutingObservation
import ComponentRoutedAgreement
import ComponentRoutedProjection
import ComponentPartition

/-! # Associativity for three synchronous LEE locations

The two trees below run actual binary joins of the same three independently
saturated leaves. A group may keep a connection internal which is external in
the other tree. The common trace records activations and directed leaf wires
in execution order.
-/
set_option autoImplicit false
namespace LEE.Component.RoutedLEE
open Routing

inductive Site where
  | first | middle | last
  deriving DecidableEq, Repr

variable {A M O E : Type} {S : A → Type}

private def bucket [DecidableEq A] (place : A → Site) (h : Handlers A M O E S) (k : Site) :
    Network (Packet Site A M) (Mark Site A M O) (Failure E) (State place k M S) :=
  ⟨fun pkt => decide (pkt.1 = k), leaf place k h⟩

private def packLeft {V : Site → Type} (s : (k : Site) → V k) := ((s .first, s .middle), s .last)
private def packRight {V : Site → Type} (s : (k : Site) → V k) := (s .first, (s .middle, s .last))

private def unpackLeft {V : Site → Type} (s : (V .first × V .middle) × V .last) : (k : Site) → V k
  | .first => s.1.1
  | .middle => s.1.2
  | .last => s.2

private def unpackRight {V : Site → Type} (s : V .first × (V .middle × V .last)) : (k : Site) → V k
  | .first => s.1
  | .middle => s.2.1
  | .last => s.2.2

private def runLeft {I X F : Type} {V : Site → Type} (p : (k : Site) → Network I X F (V k)) :
    Node I X F ((k : Site) → V k) := fun s i =>
  Part.map (mapState unpackLeft) ((((p .first).join (p .middle)).join (p .last)).run (packLeft s) i)

/-- First join the first and middle leaves, then connect the last leaf. -/
def leftGrouped [DecidableEq A] (place : A → Site) (h : Handlers A M O E S) :
    Node (Packet Site A M) (Mark Site A M O) (Failure E) (States place M S) :=
  runLeft (bucket place h)

/-- First join the middle and last leaves, then connect the first leaf. -/
def rightGrouped [DecidableEq A] (place : A → Site) (h : Handlers A M O E S) :
    Node (Packet Site A M) (Mark Site A M O) (Failure E) (States place M S) := fun s i =>
  let p := bucket place h
  Part.map (mapState unpackRight) (((p .first).join ((p .middle).join (p .last))).run (packRight s) i)

/-- Plain equality of partial components. All three local machine states and
their saved caller locations are compared, including on entry through an
outstanding continuation. No totality or initialized-stack hypothesis is used. -/
theorem three_way_assoc [DecidableEq A] (place : A → Site) (h : Handlers A M O E S) :
    leftGrouped place h = rightGrouped place h := by
  let p := bucket place h
  have disjoint (i : Packet Site A M) :
      ((p .middle).owns i || (p .last).owns i) = true → (p .first).owns i = false := by
    obtain ⟨k, _⟩ := i
    cases k <;> simp [p, bucket]
  funext s i
  have same := Network.join_assoc (p .first) (p .middle) (p .last) disjoint (packLeft s) i
  change _ = Part.map (mapState (unpackRight (V := fun k => State place k M S)))
    (((p .first).join ((p .middle).join (p .last))).run (packRight s) i)
  rw [show ((p .first).join ((p .middle).join (p .last))).run (packRight s) i = _ from same,
    Part.map_map]
  apply congrArg (fun f => Part.map f ((((p .first).join (p .middle)).join (p .last)).run (packLeft s) i))
  funext out
  cases out with
  | error => rfl
  | ok pair =>
    obtain ⟨burst, v⟩ := pair
    apply congrArg (fun w => Except.ok (burst, w))
    funext k
    cases k <;> rfl

/-- Run the three saturated leaves with an observer applied before joining.
For `cutPort cut` the only marks exported by the leaves are the chosen wire. -/
def observeLeaves {X : Type} [DecidableEq A] (place : A → Site) (h : Handlers A M O E S)
    (f : Mark Site A M O → Option X) : Node (Packet Site A M) X (Failure E) (States place M S) :=
  runLeft (fun k => (bucket place h k).observe f)

/-- The observer can erase marks at their source. The equality retains the
outward packet and the full leaf states as well as the selected marks. -/
theorem observe_at_source {X : Type} [DecidableEq A] (place : A → Site) (h : Handlers A M O E S)
    (f : Mark Site A M O → Option X) :
    filterEvents f (leftGrouped place h) = observeLeaves place h f := by
  let p := bucket place h
  let group := ((p .first).join (p .middle)).join (p .last)
  let observedGroup := (((p .first).observe f).join ((p .middle).observe f)).join ((p .last).observe f)
  have observed : group.observe f = observedGroup := by
    simp only [group, observedGroup, Network.observe_join]
  funext s i
  change Part.map (filterResult f)
      (Part.map (mapState (unpackLeft (V := fun k => State place k M S))) (group.run (packLeft s) i)) =
    Part.map (mapState (unpackLeft (V := fun k => State place k M S))) (observedGroup.run (packLeft s) i)
  rw [← observed]
  simp only [Network.observe, filterEvents, Part.map_map, Network.filter_mapState]

private theorem flat_dispatch [DecidableEq A] (place : A → Site) (h : Handlers A M O E S) :
    let p := bucket place h
    Commutes (packLeft (V := fun k => State place k M S)) (flat place h)
      (((p .first).dispatch (p .middle)).dispatch (p .last)).run := by
  intro p s i
  obtain ⟨k, input⟩ := i
  cases k <;> simp [p, bucket, Network.dispatch, flat, packLeft, Part.map_map] <;>
    apply congrArg (fun f => Part.map f _) <;> funext out <;> cases out with
  | error => rfl
  | ok pair =>
    obtain ⟨burst, next⟩ := pair
    simp [mapState, Except.map, Prod.map, packLeft, Function.update, Function.comp_def]

/-- The nested component can be run by scheduling one addressed leaf at a
time. The comparison also covers suspended or malformed starting states. -/
theorem left_eq_flat [DecidableEq A] (place : A → Site) (h : Handlers A M O E S) :
    leftGrouped place h = drive (fun _ => true) (flat place h) := by
  let p := bucket place h
  let n := ((p .first).dispatch (p .middle)).dispatch (p .last)
  have covers : n.owns = fun _ => true := by
    funext i
    obtain ⟨k, _⟩ := i
    cases k <;> rfl
  funext s i
  change Part.map (mapState (unpackLeft (V := fun k => State place k M S)))
    ((((p .first).join (p .middle)).join (p .last)).run (packLeft s) i) = _
  rw [Network.left_eq_flat]
  change Part.map _ (drive n.owns n.run (packLeft s) i) = _
  rw [covers, drive_hom _ _ _ _ (flat_dispatch place h) s i, Part.map_map]
  apply Part.map_id'
  intro out
  cases out with
  | error => rfl
  | ok pair =>
    obtain ⟨burst, states⟩ := pair
    apply congrArg (fun u => Except.ok (burst, u))
    funext k
    cases k <;> rfl

/-- From a fresh root the left bracketing realizes exactly the independent
one-stack execution, with every leaf mark, all cells and empty return stacks. -/
theorem left_eq_whole [DecidableEq A] (place : A → Site) (h : Handlers A M O E S)
    (c : Whole.Cells S) (r : Request A M) :
    leftGrouped place h (fun k => initial place k c) (rootPacket place r) =
      Part.map (packWhole place) (WholeK.execute place h c r) := by
  rw [left_eq_flat, flat_eq_whole]

theorem right_eq_whole [DecidableEq A] (place : A → Site) (h : Handlers A M O E S)
    (c : Whole.Cells S) (r : Request A M) :
    rightGrouped place h (fun k => initial place k c) (rootPacket place r) =
      Part.map (packWhole place) (WholeK.execute place h c r) := by
  rw [← three_way_assoc, left_eq_whole]

/-- Recover one concrete cell per actor from the final leaf states. -/
def collectCells {K : Type} [DecidableEq K] (place : A → K) (s : States place M S) : Whole.Cells S :=
  fun a => ((s (place a)).machine.cells ⟨a, by simp [member]⟩)

/-- Observe the component through one chosen cut. Fresh rooted executions have
no outstanding port or suspended state at successful completion by `left_eq_whole`. -/
def atCut {K : Type} [DecidableEq K] (place : A → K) (cut : K → Bool) :
    Routing.Result (Packet K A M) (Mark K A M O) (Failure E) (States place M S) →
      Machine.Result (Port (Delivery A M)) (Delivery A M × O) (Failure E) (Whole.Cells S)
  | .error e => .error e
  | .ok (burst, states) => .ok (⟨cutWire cut burst.events, observations burst.events⟩, collectCells place states)

/-- At every cut, projecting the nested composition gives the existing binary
whole executor's exact wire, ordered activations, final cells and errors. -/
theorem grouped_at_cut [DecidableEq A] (place : A → Site) (cut : Site → Bool)
    (h : Handlers A M O E S) (c : Whole.Cells S) (r : Request A M) :
    Part.map (atCut place cut) (leftGrouped place h (fun k => initial place k c) (rootPacket place r)) =
      Whole.execute (cut ∘ place) h c r := by
  rw [left_eq_whole, Part.map_map, ← project_whole place cut]
  apply congrArg (fun f => Part.map f (WholeK.execute place h c r))
  funext out
  cases out with
  | error => rfl
  | ok pair => obtain ⟨tr, final⟩ := pair; rfl

/-- Both old saturated endpoints at a chosen binary cut see precisely the
projection of the three-leaf transaction at that cut. -/
theorem grouped_cut_interact [DecidableEq A] (place : A → Site) (cut : Site → Bool)
    (h : Handlers A M O E S) (c : Whole.Cells S) (r : Request A M) :
    let side := cut ∘ place
    interact (sessionEndpoints side h) (fun root => side root.target) (Partition.initial side c) r =
      Part.map (Machine.mapFinal (Partition.initial side) ∘ atCut place cut)
        (leftGrouped place h (fun k => initial place k c) (rootPacket place r)) := by
  dsimp only
  rw [Partition.partial_partition, ← Part.map_map, grouped_at_cut]

/-- Hiding all crossing marks recovers the established closed component, including divergence. -/
theorem grouped_close [DecidableEq A] (place : A → Site)
    (h : Handlers A M O E S) (c : Whole.Cells S) (r : Request A M) :
    Part.map (dropWire ∘ atCut place (fun _ => false))
      (leftGrouped place h (fun k => initial place k c) (rootPacket place r)) = close h c r := by
  rw [← Part.map_map, grouped_at_cut, close_eq_whole ((fun _ => false) ∘ place)]

end LEE.Component.RoutedLEE
