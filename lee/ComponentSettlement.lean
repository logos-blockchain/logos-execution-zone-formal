import ComponentPartition
import SettlementEffects
import SettlementOutcome

/-! A handler returns a tentative list of events and deferred publications. On success the
two are published under different policies. Only events produced on the public side enter
the receipt. Accepted publications retain each emitting side's order, public side first.
Activation ownership comes from local dispatch and is independent of the intended recipient
or eventual visibility of a publication. -/
set_option autoImplicit false
namespace LEE.Component.SettlementOutput

variable {X Ev Pub A M O E : Type} {S : A → Type}

def localOutput (effects : X → Effects Ev Pub) (publicLog privateLog : List X) : Effects Ev Pub :=
  ⟨publicLog.flatMap (fun x => (effects x).events),
   publicLog.flatMap (fun x => (effects x).publications) ++
     privateLog.flatMap (fun x => (effects x).publications)⟩

/-- Projection of the single chronological whole trace. Each activation is classified
by its firing actor, including quiet activations and actors called through reentry. -/
def wholeOutput (place : X → Bool) (effects : X → Effects Ev Pub) (log : List X) : Effects Ev Pub :=
  ⟨log.flatMap (fun x => if place x then (effects x).events else []),
   log.flatMap (fun x => if place x then (effects x).publications else []) ++
     log.flatMap (fun x => if place x then [] else (effects x).publications)⟩

private theorem flatMap_when (pick : X → Bool) (emit : X → List O) (xs : List X) :
    xs.flatMap (fun x => if pick x then emit x else []) = (xs.filter pick).flatMap emit := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases eq : pick x <;> simp [eq,ih]

private theorem flatMap_unless (pick : X → Bool) (emit : X → List O) (xs : List X) :
    xs.flatMap (fun x => if pick x then [] else emit x) = (xs.filter (fun x => !pick x)).flatMap emit := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases eq : pick x <;> simp [eq,ih]

theorem wholeOutput_filter (place : X → Bool) (effects : X → Effects Ev Pub) (log : List X) :
    wholeOutput place effects log =
      localOutput effects (log.filter place) (log.filter (fun x => !place x)) := by
  simp only [wholeOutput,localOutput,flatMap_when,flatMap_unless]

def Home (place : X → Bool) (b : Bool) (xs : List X) := ∀ x ∈ xs, place x = b

private theorem filter_home {place : X → Bool} {b : Bool} {xs : List X} (h : Home place b xs) :
    xs.filter (fun x => place x == b) = xs ∧ xs.filter (fun x => place x == !b) = [] := by
  constructor
  · exact List.filter_eq_self.mpr (by intro x hx; simp [h x hx])
  · exact List.filter_eq_nil_iff.mpr (by intro x hx; simp [h x hx])

/-- Selecting either location recovers every activation and the local burst order
from a weave, independently of whether the submitting root was private or public. -/
theorem weave_sides (place : X → Bool) (b : Bool) (mine theirs : List (List X))
    (home : Home place b mine.flatten) (away : Home place (!b) theirs.flatten) :
    (weave mine theirs).filter (fun x => place x == b) = mine.flatten ∧
    (weave mine theirs).filter (fun x => place x == !b) = theirs.flatten := by
  match mine with
  | [] =>
    have both := filter_home away
    simpa [weave] using And.intro both.2 both.1
  | xs :: rest =>
    have first : Home place b xs := fun x member => home x (by simp [member])
    have remaining : Home place (!(!b)) rest.flatten := by
      intro x member; simpa using home x (by simp [member])
    obtain ⟨keeps,drops⟩ := filter_home first
    have smaller := weave_sides place (!b) theirs rest away remaining
    simpa [weave, List.filter_append, keeps, drops] using
      And.intro (congrArg (xs ++ ·) smaller.2) smaller.1
termination_by mine.length + theirs.length
decreasing_by simp_wf; omega

theorem weave_output (place : X → Bool) (effects : X → Effects Ev Pub) (b : Bool)
    (mine theirs : List (List X)) (home : Home place b mine.flatten) (away : Home place (!b) theirs.flatten) :
    wholeOutput place effects (weave mine theirs) =
      if b then localOutput effects mine.flatten theirs.flatten
      else localOutput effects theirs.flatten mine.flatten := by
  rw [wholeOutput_filter]
  obtain ⟨first,second⟩ := weave_sides place b mine theirs home away
  cases b <;> simp_all

private theorem tick_home [DecidableEq A] {side : A → Bool} {b} {h : SideHandlers side b M O E S}
    {s e u} (step : localTick side b h s = .next (some e) u) : side e.1.target = b := by
  obtain ⟨stack,cells⟩ := s
  cases stack with
  | nil => cases step
  | cons task rest =>
    cases task with
    | sendReturn | awaitReturn => cases step
    | issue d =>
      by_cases home : side d.target = b
      · rw [localTick_issue_home _ _ _ _ _ _ home] at step
        cases fired : h ⟨d.target,home⟩ (cells ⟨d.target,home⟩) d with
        | error => simp [fired] at step
        | ok pair => obtain ⟨r,v⟩ := pair; simp [fired] at step; obtain ⟨rfl,_⟩ := step; exact home
      · rw [localTick_issue_foreign _ _ _ _ _ _ home] at step; contradiction

private theorem run_home [DecidableEq A] {side : A → Bool} {b} {h : SideHandlers side b M O E S}
    {s out} (run : LocalRun (localTick side b h) s out) :
    ∀ burst u, out = .ok (burst,u) → Home (fun x => side x.1.target) b burst.events := by
  induction run with
  | done | yield => rintro _ _ ⟨⟩; simp [Home]
  | fail => intro _ _ eq; contradiction
  | @next q ev q' out step _ ih =>
    intro burst u eq
    cases out with
    | error => contradiction
    | ok pair =>
      obtain ⟨nextBurst,v⟩ := pair
      cases eq
      intro e mem
      rcases List.mem_append.mp mem with head | tail
      · cases ev with
        | none => contradiction
        | some val => obtain rfl : e = val := List.mem_singleton.mp head; exact tick_home step
      · exact ih _ _ rfl e tail

theorem burst_home [DecidableEq A] {side : A → Bool} {b} {h : SideHandlers side b M O E S}
    {s i xs n u} (fired : .ok (⟨xs,n⟩,u) ∈ saturate side b h s i) :
    Home (fun x => side x.1.target) b xs := by
  have run := (mem_saturate_iff ..).mp fired
  cases ack : acceptInput (E := E) side b s i with
  | error => simp [ack] at run
  | ok active => rw [ack] at run; exact run_home run _ _ rfl

theorem play_home [DecidableEq A] {side : A → Bool} {b} {h : SideHandlers side b M O E S}
    {s i w chunks u} (p : Plays b (saturate side b h) i s w chunks u) :
    Home (fun x => side x.1.target) b chunks.flatten := by
  induction p with
  | idle => simp [Home]
  | receive _ ih => exact ih
  | finish fired => simpa using burst_home fired
  | send fired _ ih =>
    intro x member
    rcases List.mem_append.mp member with first | rest
    · exact burst_home fired x first
    · exact ih x rest

/-- A split settlement observer needs only the two local logs, the common exact wire,
and the two resulting stores. Its assembly never consumes the chronological whole trace. -/
theorem output_partition_iff [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (effects : (Delivery A M × O) → Effects Ev Pub) (c final : Whole.Cells S) (r : Request A M)
    (w : List (Bool × Port (Delivery A M))) (out : Effects Ev Pub) :
    let b := side r.target
    let p := sessionEndpoints side h
    (∃ activations, .ok (⟨w,activations⟩,final) ∈ Whole.execute side h c r ∧
      wholeOutput (fun x => side x.1.target) effects activations = out) ↔
    ∃ mine theirs,
      Plays b (p b) (some (.start r)) (Partition.initial side c b) w mine (Partition.initial side final b) ∧
      Plays (!b) (p (!b)) none (Partition.initial side c (!b)) w theirs (Partition.initial side final (!b)) ∧
      (if b then localOutput effects mine.flatten theirs.flatten
       else localOutput effects theirs.flatten mine.flatten) = out := by
  dsimp only
  let b := side r.target
  have project {mine theirs}
      (left : Plays b (sessionEndpoints side h b) (some (.start r)) (Partition.initial side c b) w mine
        (Partition.initial side final b))
      (right : Plays (!b) (sessionEndpoints side h (!b)) none (Partition.initial side c (!b)) w theirs
        (Partition.initial side final (!b))) :=
    @weave_output (Delivery A M × O) Ev Pub (fun x => side x.1.target) effects (side r.target)
      mine theirs (play_home (side := side) (h := fun a => h a.val) left)
      (play_home (side := side) (h := fun a => h a.val) right)
  constructor
  · rintro ⟨xs,whole,observed⟩
    obtain ⟨mine,theirs,left,right,rfl⟩ := (Partition.partition_iff side h c final r w xs).mp whole
    exact ⟨mine,theirs,left,right,(project left right).symm.trans observed⟩
  · rintro ⟨mine,theirs,left,right,observed⟩
    exact ⟨weave mine theirs,(Partition.partition_iff side h c final r w _).mpr ⟨mine,theirs,left,right,rfl⟩,
      (project left right).trans observed⟩

end LEE.Component.SettlementOutput
