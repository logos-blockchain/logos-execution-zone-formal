import ComponentMonoidal

/-! Two independent one-location families share no external state. The first
turn crosses internally, then yields a third-location call. Re-entry during
that suspension must return to the outside caller and preserve the waiting
original caller. -/
set_option autoImplicit false
namespace LEE.Component.Monoidal.Examples
open RoutedLEE Routing
abbrev Cells (_ : Nat) := Nat
private def place (a : Nat) := a
private def left (k : Nat) := k == 0
private def right (k : Nat) := k == 1
private def both := union left right
private def h₀ : Family place left Nat Nat Unit Cells := fun _ _ n d =>
  .ok (⟨n,if d.message = 0 then [⟨1,11⟩] else []⟩,n+1)
private def h₁ : Family place right Nat Nat Unit Cells := fun _ _ n _ =>
  .ok (⟨n,[⟨2,22⟩]⟩,n+1)
private def hBoth := unionFamily place h₀ h₁
private def first : Location both := ⟨0,rfl⟩
private def second : Location both := ⟨1,rfl⟩
private abbrev Heap := GroupState place both Nat Cells
private def init : Heap := fun _ => ⟨⟨[],fun _ => 3⟩,[]⟩
private def root : Request Nat Nat := ⟨0,0⟩
private def d₀ := stamp none root
private def d₁ : Delivery Nat Nat := ⟨some 0,1,11⟩
private def d₂ : Delivery Nat Nat := ⟨some 1,2,22⟩
private def d₃ : Delivery Nat Nat := ⟨some 2,0,33⟩
private def saved₀ : State place 0 Nat Cells :=
  ⟨⟨[.awaitReturn],Function.update (init first).machine.cells ⟨0,rfl⟩ 4⟩,[]⟩
private def saved₁ : State place 1 Nat Cells :=
  ⟨⟨[.awaitReturn,.sendReturn],Function.update (init second).machine.cells ⟨1,rfl⟩ 4⟩,[0]⟩
private def splitState := restrict (l := left) (r := right) (V := fun k => State place k Nat Cells)
private def mid : Heap := Function.update init first saved₀
private def paused : Heap := Function.update mid second saved₁
private def afterNested : Heap := Function.update paused first
  ⟨⟨[.awaitReturn],Function.update (paused first).machine.cells ⟨0,rfl⟩ 5⟩,[]⟩
private def marks : List (Mark Nat Nat Nat Nat) :=
  [.activation d₀ 3,.crossing 0 1 (.call d₁),.activation d₁ 3,.crossing 1 2 (.call d₂)]
private def apart (k : Nat) (inside : right k = true) : left k = false := by
  have : k = 1 := by simpa [right] using inside
  subst k; rfl

private theorem local_to_step (s : Heap) (k : Location both) (i)
    {out : Except (Failure Unit) (Burst (Port (Delivery Nat Nat)) (Delivery Nat Nat × Nat) ×
        SideState (member place k.val) true Nat Cells)}
    (localOut : out ∈ saturate (member place k.val) true (hBoth k) (s k).machine i) :
    mapState (Function.update s k) (finish place k.val (enter place (s k).callers i) out) ∈
      (familyStep place both hBoth).run s (k.val,i) := by
  simp only [familyStep,k.property,dif_pos]
  apply Part.mem_map
  simpa only [leafLocal,if_pos rfl] using Part.mem_map (finish place k.val (enter place (s k).callers i)) localOut

private theorem turn (s : Heap) (k : Location both) (i ev port next)
    (localOut : .ok (⟨ev,some port⟩,next) ∈ saturate (member place k.val) true (hBoth k) (s k).machine i) :
    mapState (Function.update s k) (finish place k.val (enter place (s k).callers i)
      (.ok (⟨ev,some port⟩,next))) ∈ (familyStep place both hBoth).run s (k.val,i) :=
  local_to_step s k i localOut

private theorem active_yield {A M O E T : Type} {t : T → Tick (Delivery A M × O) (Port (Delivery A M)) E T}
    {s u v e p} (one : t s = .next (some e) u) (two : t u = .yield p v) :
    LocalRun t s (.ok (⟨[e],some p⟩,v)) := .next one (.yield two)

local macro "oneActor" : tactic => `(tactic|
  (apply (mem_saturate_iff ..).mpr
   exact active_yield rfl rfl))

theorem external_call :
    (group place both hBoth).run init (0,.start root) =
      Part.some (.ok (⟨marks,some (2,.incoming (.call d₂))⟩,paused)) := by
  have x := turn init first (.start root) [(d₀,3)] (.call d₁) saved₀.machine (by oneActor)
  have y := turn mid second (.incoming (.call d₁)) [(d₁,3)] (.call d₂) saved₁.machine (by oneActor)
  apply Part.eq_some_iff.mpr
  apply mem_drive_iff.mpr
  exact Routing.Run.follow x rfl (.leave y rfl)

theorem joined_external_call :
    ((group place left h₀).join (group place right h₁)).run (splitState init) (0,.start root) =
      Part.some (.ok (⟨marks,some (2,.incoming (.call d₂))⟩,splitState paused)) := by
  have same := union_group place h₀ h₁ apart init (0,.start root)
  change _ = Part.map _ ((group place both hBoth).run init (0,.start root)) at same
  rw [external_call] at same
  exact same

theorem reentry_returns_outside :
    (group place both hBoth).run paused (0,.incoming (.call d₃)) =
      Part.some (.ok (⟨[.activation d₃ 4,.crossing 0 2 .returned],some (2,.incoming .returned)⟩,afterNested)) ∧
      (afterNested first).machine.stack = [.awaitReturn] ∧
      (afterNested second).machine.stack = [.awaitReturn,.sendReturn] := by
  refine ⟨?_,rfl,rfl⟩
  have x := turn paused first (.incoming (.call d₃)) [(d₃,4)] .returned (afterNested first).machine (by oneActor)
  apply Part.eq_some_iff.mpr
  exact mem_drive_iff.mpr (.leave x rfl)

private def singleCall : Request Nat Nat := ⟨1,9⟩
private def quiet : Request Nat Nat := ⟨0,9⟩
private def isolated₁ : State place 1 Nat Cells :=
  ⟨⟨[.awaitReturn],Function.update (init second).machine.cells ⟨1,rfl⟩ 4⟩,[]⟩
private def onlySecond : Heap := Function.update init second isolated₁

/-- This state with just one busy location is reachable by a genuine outward
call from the other group's actor. -/
theorem only_second_busy :
    (group place both hBoth).run init (1,.start singleCall) =
      Part.some (.ok (⟨[.activation (stamp none singleCall) 3,.crossing 1 2 (.call d₂)],
                       some (2,.incoming (.call d₂))⟩,onlySecond)) := by
  have x := turn init second (.start singleCall) [(stamp none singleCall,3)]
    (.call d₂) isolated₁.machine (by oneActor)
  exact Part.eq_some_iff.mpr (mem_drive_iff.mpr (.leave x rfl))

private def succeeds {F V : Type} (p : Part (Except F V)) : Prop := ∃ v, .ok v ∈ p

private theorem free_site : succeeds ((group place both hBoth).run onlySecond (0,.start quiet)) := by
  let c := Function.update (onlySecond first).machine.cells ⟨0,rfl⟩ 4
  let final : State place 0 Nat Cells := ⟨⟨[],c⟩,[]⟩
  let clocked : SideState (member place 0) true Nat Cells := ⟨[],c⟩
  have burst : .ok (⟨[(stamp none quiet,3)],none⟩,clocked) ∈
      saturate (member place 0) true (hBoth first) (onlySecond first).machine (.start quiet) := by
    apply (mem_saturate_iff ..).mpr
    have a : localTick (member place 0) true (hBoth first)
        ⟨[.issue (stamp none quiet)],(onlySecond first).machine.cells⟩ =
        .next (some (stamp none quiet,3)) clocked := rfl
    have b : localTick (member place 0) true (hBoth first) clocked = .done clocked := rfl
    exact LocalRun.next a (.done b)
  refine ⟨(⟨[.activation (stamp none quiet) 3],none⟩, Function.update onlySecond first final),?_⟩
  exact mem_drive_iff.mpr (.finish (local_to_step onlySecond first (.start quiet) burst))

private theorem busy_site : ¬ succeeds ((group place both hBoth).run onlySecond (1,.start singleCall)) := by
  have denied : .error (.protocol : Failure Unit) ∈ saturate (member place 1) true
      (hBoth second) (onlySecond second).machine (.start singleCall) := (mem_saturate_iff ..).mpr rfl
  have fault : .error (.protocol : Failure Unit) ∈ (group place both hBoth).run onlySecond (1,.start singleCall) :=
    mem_drive_iff.mpr (.reject (local_to_step onlySecond second (.start singleCall) denied))
  rintro ⟨_,ok⟩
  cases Part.mem_unique ok fault

/-- Co-locate the same handlers with the same stamped requests in one ordinary
endpoint. It has one stack and hence a single start-admission condition. -/
private def oneFamily : SideHandlers both true Nat Nat Unit Cells := fun a =>
  hBoth a ⟨a.val,by simp [member,place]⟩

/-- There is no representation of even this reachable suspended state by a
single saturated endpoint preserving *every* offered root start. The free
site admits a fresh root and the busy site rejects one; a single stack tests
emptiness uniformly. This counterexample does not use a forged return.
A physical coalescing law must specify admissible external turns. -/
theorem no_unrestricted_coalescing (q : SideState both true Nat Cells) :
    ¬ (∀ r : Request Nat Nat,
      succeeds ((group place both hBoth).run onlySecond (r.target,.start r)) ↔
        succeeds (saturate both true oneFamily q (.start r))) := by
  intro allRoots
  obtain ⟨stack,cells⟩ := q
  cases stack with
  | nil =>
    apply busy_site
    apply (allRoots singleCall).mpr
    let cell : {a // both a = true} := ⟨1,rfl⟩
    let updated := Function.update cells cell (cells cell + 1)
    let v : SideState both true Nat Cells := ⟨[.awaitReturn],updated⟩
    refine ⟨(⟨[(stamp none singleCall,cells cell)],some (.call d₂)⟩,v),?_⟩
    oneActor
  | cons frame rest =>
    obtain ⟨v,ok⟩ := (allRoots quiet).mp free_site
    rw [mem_saturate_iff] at ok
    change Except.ok v = Except.error (.protocol : Failure Unit) at ok
    contradiction

end LEE.Component.Monoidal.Examples
