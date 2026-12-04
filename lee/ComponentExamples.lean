import ComponentInteraction
import ComponentSaturation

/-! # Finite callbacks and divergent composition

Both examples use the actor-family saturation and its actual interaction.
-/
set_option autoImplicit false
namespace LEE.Component.Examples

private theorem step_yield {X W F Q : Type} {tick : Q → Tick X W F Q}
    {q q' q'' : Q} {x : X} {p : W} (first : tick q = .next (some x) q')
    (second : tick q' = .yield p q'') :
    LocalRun tick q (.ok (⟨[x], some p⟩, q'')) := .next first (.yield second)

namespace Callback

inductive Actor where | p0 | v | p1 | v2 deriving DecidableEq, Repr
inductive Message where | root | visit | c1 | c2 | quiet deriving DecidableEq, Repr

def side : Actor → Bool
  | .p0 | .p1 => false
  | .v | .v2 => true

abbrev Cell : Actor → Type
  | .p0 => Bool
  | .v | .p1 => Nat
  | .v2 => Unit

def initialCell : (a : Actor) → Cell a
  | .p0 => false
  | .v => 3
  | .p1 => 5
  | .v2 => ()

def handler : (a : Actor) → Cell a → Delivery Actor Message →
    Except Unit (Response Actor Message Nat × Cell a)
  | .p0, s, ⟨none, .p0, .root⟩ => .ok (⟨if s then 1 else 0, [⟨.v, .visit⟩]⟩, true)
  | .v, s, ⟨some .p0, .v, .visit⟩ => .ok (⟨s, [⟨.p1, .c1⟩, ⟨.p1, .c2⟩]⟩, s + 1)
  | .p1, s, ⟨some .v, .p1, .c1⟩ => .ok (⟨s, [⟨.v2, .quiet⟩]⟩, s + 1)
  | .p1, s, ⟨some .v, .p1, .c2⟩ => .ok (⟨s, []⟩, s + 1)
  | .v2, _, ⟨some .p1, .v2, .quiet⟩ => .ok (⟨9, []⟩, ())
  | _, _, _ => .error ()

abbrev State (b : Bool) := SideState side b Message Cell

-- Both cells contain Nat. A false-side state can address only its own actor.
example (q : State false) : Nat := by
  fail_if_success exact q.cells ⟨.v, rfl⟩
  exact q.cells ⟨.p1, rfl⟩

def initial : PairState State := fun _ => ⟨[], fun a => initialCell a.val⟩

def participants : Endpoints (Request Actor Message) (Port (Delivery Actor Message))
    (Delivery Actor Message × Nat) (Failure Unit) State :=
  fun b => saturate side b (fun a => handler a.val)

def root : Request Actor Message := ⟨.p0, .root⟩
def visit : Delivery Actor Message := ⟨some .p0, .v, .visit⟩
def first : Delivery Actor Message := ⟨some .v, .p1, .c1⟩
def nested : Delivery Actor Message := ⟨some .p1, .v2, .quiet⟩
def second : Delivery Actor Message := ⟨some .v, .p1, .c2⟩

def expected : Transcript (Port (Delivery Actor Message)) (Delivery Actor Message × Nat) :=
  ⟨[(false, .call visit), (true, .call first), (false, .call nested),
    (true, .returned), (false, .returned), (true, .call second),
    (false, .returned), (true, .returned)],
   [(stamp none root, 0), (visit, 3), (first, 5), (nested, 9), (second, 6)]⟩

private def finished (answer : Except (Failure Unit)
    (Transcript (Port (Delivery Actor Message)) (Delivery Actor Message × Nat) × PairState State)) : Prop :=
  match answer with
  | .error _ => False
  | .ok (t, q) => t = expected ∧ (q false).stack = [] ∧ (q true).stack = [] ∧
      (q false).cells ⟨.p0, rfl⟩ = true ∧ (q true).cells ⟨.v, rfl⟩ = 4 ∧
      (q false).cells ⟨.p1, rfl⟩ = 7 ∧ (q true).cells ⟨.v2, rfl⟩ = ()

local macro "burstProof" : term => `(by
  apply (mem_saturate_iff ..).mpr
  first | exact step_yield rfl rfl | exact LocalRun.yield rfl | exact LocalRun.done rfl)

private theorem callback_exchange : ∃ out, Exchange participants false (.start root) initial out ∧ finished out := by
  refine ⟨_, .emit burstProof (.emit burstProof (.emit burstProof (.emit burstProof
    (.emit burstProof (.emit burstProof (.emit burstProof (.emit burstProof (.finish burstProof)))))))), ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The second private callback reads 6 after the first wrote it and the nested
public activation returned. All eight directed boundary moves and all senders
are observed, as are the final cells and both empty local stacks. -/
theorem eight_edges :
    ∃ q, .ok (expected, q) ∈ interact participants (fun r => side r.target) initial root ∧
      (q false).stack = [] ∧ (q true).stack = [] ∧
      (q false).cells ⟨.p0, rfl⟩ = true ∧ (q true).cells ⟨.v, rfl⟩ = 4 ∧
      (q false).cells ⟨.p1, rfl⟩ = 7 ∧ (q true).cells ⟨.v2, rfl⟩ = () := by
  obtain ⟨out, run, result⟩ := callback_exchange
  cases out with
  | error e => exact False.elim result
  | ok pair =>
    obtain ⟨t, q⟩ := pair
    obtain ⟨rfl, cells⟩ := result
    exact ⟨q, mem_interact_iff.mpr run, cells⟩

/-- With independent existential observations and final states on each side, the
local plays accept exactly the fixture's eight directed calls and returns. -/
theorem accepted_wire_iff (wire : List (Bool × Port (Delivery Actor Message))) :
    ((∃ chunks final, Plays false (participants false) (some (.start root))
        (initial false) wire chunks final) ∧
     (∃ chunks final, Plays true (participants true) none (initial true) wire chunks final)) ↔
      wire = expected.wire := by
  obtain ⟨successor, actual, _⟩ := eight_edges
  constructor
  · rintro ⟨⟨mine, privateState, left⟩, ⟨theirs, publicState, right⟩⟩
    let final : PairState State := fun | false => privateState | true => publicState
    obtain ⟨_, run⟩ := (mem_interact_wire_iff (p := participants) (route := fun r => side r.target)
      (r := root) (s := initial) (u := final) (wire := wire)).mpr
        ⟨⟨mine,left⟩, ⟨theirs,right⟩⟩
    exact congrArg (fun p : Transcript (Port (Delivery Actor Message)) (Delivery Actor Message × Nat) ×
      PairState State => p.1.wire) (Except.ok.inj (Part.mem_unique run actual))
  · rintro rfl
    obtain ⟨⟨mine,left⟩, ⟨theirs,right⟩⟩ := (mem_interact_wire_iff (p := participants)
      (route := fun r => side r.target) (r := root) (s := initial) (u := successor)
      (wire := expected.wire)).mp ⟨expected.events, actual⟩
    exact ⟨⟨mine,_,left⟩, ⟨theirs,_,right⟩⟩

/-- A wire caller claiming a sender on the receiving side fails at ingress. -/
theorem forged_local_sender :
    .error (.protocol : Failure Unit) ∈ participants false (initial false)
      (.incoming (.call ⟨some .p0, .p1, .c1⟩)) :=
  (mem_saturate_iff ..).mpr rfl

end Callback

namespace Bounce

abbrev Cell (_ : Bool) := Unit
abbrev State (b : Bool) := SideState id b Unit Cell
abbrev In := Input (Request Bool Unit) (Port (Delivery Bool Unit))

def handler (b : Bool) : SideHandlers id b Unit Unit Empty Cell :=
  fun actor _ _ => .ok (⟨(), [⟨!actor.val, ()⟩]⟩, ())

def participants : Endpoints (Request Bool Unit) (Port (Delivery Bool Unit))
    (Delivery Bool Unit × Unit) (Failure Empty) State :=
  fun b => saturate id b (handler b)

def ping (b : Bool) : Delivery Bool Unit := ⟨some b, !b, ()⟩

/-- A start requires an empty stack. An incoming ping needs only the peer's
correctly stamped delivery, however many outstanding continuations have accumulated. -/
inductive Applicable (b : Bool) (q : State b) : In → Prop where
  | root : q.stack = [] → Applicable b q (.start ⟨b, ()⟩)
  | incoming : Applicable b q (.incoming (.call (ping (!b))))

private theorem fires (b : Bool) (d : Delivery Bool Unit) (home : d.target = b)
    (rest : List (Task Bool Unit)) (cells : SideCells id b Cell) :
    LocalRun (localTick id b (handler b)) ⟨.issue d :: rest, cells⟩
      (.ok (⟨[(d, ())], some (.call (ping b))⟩, ⟨.awaitReturn :: rest, cells⟩)) := by
  apply step_yield (q' := ⟨.issue (ping b) :: rest, cells⟩)
  · rw [localTick_issue_home id b _ _ _ _ home]
    simp [handler, home, stamp, ping]
  · exact localTick_issue_foreign id b _ cells (ping b) rest (by simp [ping])

/-- Each of the two components returns a defined result on every input and
local state. This includes protocol errors on malformed inputs or stacks. -/
theorem endpoint_total (b : Bool) (q : State b) (i : In) : (participants b q i).Dom := by
  apply Part.dom_iff_mem.mpr
  simp only [participants, mem_saturate_iff]
  cases acceptInput (E := Empty) id b q i with
  | error e => exact ⟨.error e, rfl⟩
  | ok active =>
    obtain ⟨tasks, cells⟩ := active
    cases tasks with
    | nil => exact ⟨_, .done rfl⟩
    | cons job rest =>
      cases job with
      | sendReturn => exact ⟨_, .yield rfl⟩
      | awaitReturn => exact ⟨_, .fail rfl⟩
      | issue d =>
        by_cases home : d.target = b
        · exact ⟨_, fires b d home rest cells⟩
        · exact ⟨_, .yield (localTick_issue_foreign id b _ cells d rest home)⟩

/-- Each valid root or receipt on either side fires exactly once and emits its
own outgoing ping. It is defined even in the unbounded alternating transaction. -/
theorem each_turn_yields {b : Bool} {q : State b} {i : In} (valid : Applicable b q i) :
    ∃ d u, .ok (⟨[(d, ())], some (.call (ping b))⟩, u) ∈ participants b q i := by
  cases valid with
  | root empty =>
    refine ⟨stamp none ⟨b, ()⟩, ⟨[.awaitReturn], q.cells⟩, (mem_saturate_iff ..).mpr ?_⟩
    simpa [acceptInput, empty] using fires b (stamp none ⟨b, ()⟩) rfl [] q.cells
  | incoming =>
    refine ⟨ping (!b), ⟨.awaitReturn :: .sendReturn :: q.stack, q.cells⟩, (mem_saturate_iff ..).mpr ?_⟩
    have home : (ping (!b)).target = b := by simp [ping]
    simpa [acceptInput, ping] using fires b (ping (!b)) home (.sendReturn :: q.stack) q.cells

private theorem no_exchange {b : Bool} {i : In} {s : PairState State} {out}
    (run : Exchange participants b i s out) : ¬ Applicable b (s b) i := by
  induction run with
  | reject step =>
    intro valid
    obtain ⟨_, _, sent⟩ := each_turn_yields valid
    cases Part.mem_unique step sent
  | finish step =>
    intro valid
    obtain ⟨_, _, sent⟩ := each_turn_yields valid
    cases Part.mem_unique step sent
  | @emit b i s ev w u out step _ ih =>
    intro valid
    obtain ⟨d, v, sent⟩ := each_turn_yields valid
    obtain rfl : w = .call (ping b) := by
      have eq := Part.mem_unique step sent
      exact Option.some.inj (congrArg (fun (x : Burst (Port (Delivery Bool Unit)) _ × State b) =>
        x.1.next) (Except.ok.inj eq))
    apply ih
    simpa using (Applicable.incoming (b := !b) (q := putSide s b u (!b)))

/-- Both local bursts always yield a port on reachable inputs, but this particular
composition never has a finite result, including a defined rejection. -/
theorem infinite_bounce (b : Bool) (s : PairState State) (empty : (s b).stack = []) :
    interact participants Request.target s ⟨b, ()⟩ = Part.none := by
  ext out
  constructor
  · intro defined
    exact False.elim (no_exchange (mem_interact_iff.mp defined) (.root empty))
  · simp

end Bounce

namespace SelfSend

abbrev Cell (_ : Unit) := Unit
abbrev side (_ : Unit) := false
abbrev State := SideState side false Unit Cell
def handler : SideHandlers side false Unit Unit Empty Cell :=
  fun _ _ _ => .ok (⟨(), [⟨(), ()⟩]⟩, ())

private def pending (q : State) := ∃ d, q.stack = [.issue d]

private theorem repeats {q : State} (p : pending q) :
    ∃ event next, localTick side false handler q = .next event next ∧ pending next := by
  obtain ⟨stack, cells⟩ := q
  obtain ⟨d, rfl⟩ := p
  exact ⟨_, _, (localTick_issue_home side false handler cells d [] rfl), _, rfl⟩

private theorem no_burst {q : State} {out} (run : LocalRun (localTick side false handler) q out) :
    ¬ pending q := by
  induction run with
  | done eq | yield eq | fail eq =>
    intro p
    obtain ⟨_, _, next, _⟩ := repeats p
    rw [eq] at next
    contradiction
  | next eq _ ih =>
    intro p
    obtain ⟨_, _, next, p'⟩ := repeats p
    rw [eq] at next
    cases next
    exact ih p'

/-- The only actor succeeds on every individual delivery and requests another
delivery to itself. Its initial saturated burst already has an empty domain here. -/
theorem saturated_self_send_undefined :
    saturate side false handler ⟨[], fun _ => ()⟩ (.start ⟨(), ()⟩) = Part.none := by
  ext out
  constructor
  · intro mem
    have run := (mem_saturate_iff ..).mp mem
    exact False.elim (no_burst run ⟨_, rfl⟩)
  · simp

end SelfSend
end LEE.Component.Examples
