import ComponentSaturation

/-! # Routing saturated LEE leaves

A packet addresses a leaf and carries the existing root or port input. Each leaf
owns its local scheduler, its cells, and the locations to which its pending
incoming calls must return. A yield emits one crossing mark after the burst's
activations. Receiving a packet adds no crossing mark.
-/
set_option autoImplicit false
namespace LEE.Component.RoutedLEE

variable {K A M O E : Type} {S : A → Type}

abbrev Packet (K A M : Type) := K × Input (Request A M) (Port (Delivery A M))

def rootPacket (place : A → K) (r : Request A M) : Packet K A M := (place r.target,.start r)

inductive Mark (K A M O : Type) where
  | activation (d : Delivery A M) (observation : O)
  | crossing (source destination : K) (port : Port (Delivery A M))
  deriving DecidableEq, Repr

def observations (marks : List (Mark K A M O)) : List (Delivery A M × O) :=
  marks.filterMap fun
    | .activation d o => some (d,o)
    | .crossing .. => none

def crossings (marks : List (Mark K A M O)) : List (K × K × Port (Delivery A M)) :=
  marks.filterMap fun
    | .activation .. => none
    | .crossing src dst p => some (src,dst,p)

/-- Observe a directed port exactly when it crosses the selected binary cut. -/
abbrev cutPort (cut : K → Bool) : Mark K A M O → Option (Bool × Port (Delivery A M))
  | .activation .. => none
  | .crossing src dst p => if cut src = cut dst then none else some (cut src,p)

/-- The exact ordered wire at a binary cut, tagged with the sending side. -/
def cutWire (cut : K → Bool) (marks : List (Mark K A M O)) : List (Bool × Port (Delivery A M)) :=
  marks.filterMap (cutPort cut)

def member [DecidableEq K] (place : A → K) (k : K) (a : A) := decide (place a = k)

structure State [DecidableEq K] (place : A → K) (k : K) (M : Type) (S : A → Type) where
  machine : SideState (member place k) true M S
  callers : List K

def initial [DecidableEq K] (place : A → K) (k : K) (cells : (a : A) → S a) :
    State place k M S := ⟨⟨[], fun a => cells a.val⟩, []⟩

/-- Compute the caller stack for a burst. Saturation still checks the input:
an incoming call must target this leaf and identify a sender outside it.
Only successful bursts can expose this updated stack. -/
def enter (place : A → K) (callers : List K) :
    Input (Request A M) (Port (Delivery A M)) → List K
  | .incoming (.call ⟨some a,_,_⟩) => place a :: callers
  | _ => callers

def activations (xs : List (Delivery A M × O)) : List (Mark K A M O) :=
  xs.map fun (d,o) => .activation d o

/-- An emitted call keeps the saved callers. An emitted return consumes one. -/
def destination (place : A → K) (callers : List K) :
    Port (Delivery A M) → Option (K × List K)
  | .call d => some (place d.target, callers)
  | .returned => match callers with
    | [] => none
    | dst :: rest => some (dst,rest)

/-- Add the packet address and an emission mark to the actual local yield. A
call uses its receiver's location. A return removes the innermost saved caller. -/
def finish [DecidableEq K] (place : A → K) (k : K) (callers : List K) :
    Except (Failure E) (Burst (Port (Delivery A M)) (Delivery A M × O) × SideState (member place k) true M S) →
      Except (Failure E) (Burst (Packet K A M) (Mark K A M O) × State place k M S)
  | .error e => .error e
  | .ok (burst, q) =>
    let events := activations burst.events
    match burst.next with
    | none => .ok (⟨events,none⟩, ⟨q,callers⟩)
    | some p => match destination place callers p with
      | none => .error .protocol
      | some (dst,remaining) =>
        .ok (⟨events ++ [.crossing k dst p], some (dst,.incoming p)⟩, ⟨q,remaining⟩)

def leafLocal [DecidableEq K] [DecidableEq A] (place : A → K) (k : K)
    (h : SideHandlers (member place k) true M O E S) :
    Open (Packet K A M) (Burst (Packet K A M) (Mark K A M O)) (Failure E) (State place k M S) :=
  fun q packet => if packet.1 = k then
    Part.map (finish place k (enter place q.callers packet.2))
      (saturate (member place k) true h q.machine packet.2)
  else Part.some (.error .protocol)

def leaf [DecidableEq K] [DecidableEq A] (place : A → K) (k : K) (h : Handlers A M O E S) :=
  leafLocal place k (fun a => h a.val)

/-- Full graph at a correctly routed input. An accepted ingress uses exactly
the existing local tick graph. Rejected ingress precedes any caller-stack change. -/
theorem mem_leafLocal_iff [DecidableEq K] [DecidableEq A] (place : A → K) (k : K)
    (h : SideHandlers (member place k) true M O E S) (q : State place k M S) (i out) :
    out ∈ leafLocal place k h q (k,i) ↔ ∃ localOut,
      (match acceptInput (member place k) true q.machine i with
       | .error e => localOut = .error e
       | .ok active => LocalRun (localTick (member place k) true h) active localOut) ∧
      finish place k (enter place q.callers i) localOut = out := by
  cases ack : acceptInput (E := E) (member place k) true q.machine i <;>
    simp [leafLocal, Part.mem_map_iff, mem_saturate_iff, ack]

theorem of_saturate [DecidableEq K] [DecidableEq A] (place : A → K) (k : K)
    {h : Handlers A M O E S} {q : State place k M S} {i localOut}
    (run : localOut ∈ saturate (member place k) true (fun a => h a.val) q.machine i) :
    finish place k (enter place q.callers i) localOut ∈ leaf place k h q (k,i) := by
  simpa only [leaf, leafLocal, if_pos rfl] using Part.mem_map (finish place k (enter place q.callers i)) run

theorem undefined_of_saturate [DecidableEq K] [DecidableEq A] (place : A → K) (k : K)
    {h : Handlers A M O E S} {q : State place k M S} {i}
    (diverges : saturate (member place k) true (fun a => h a.val) q.machine i = Part.none) :
    leaf place k h q (k,i) = Part.none := by simp [leaf, leafLocal, diverges]

end LEE.Component.RoutedLEE
