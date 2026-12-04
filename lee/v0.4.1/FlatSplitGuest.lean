import FlatRefinementCore

/-! # Running one release guest stack up to its next boundary

The numeric state for the selected placement is the only store passed to
`WorkStack.dispatch`. That function stages the write and stamps the full
ordered child list. The frame loop retains the waiting caller across a crossing.
Its finite successful bursts are compared to the independently defined ideal
component by a one-step proof. -/
set_option autoImplicit false
namespace LEE.V041.FlatSplit
open WorkStack (Actor Side Handler Job Call)
open FlatRefinement (side toDelivery toCall program number Event)
open Component (Port Delivery Task Tick SideState Input Request)

abbrev GuestState (b : Bool) := SideState side b Nat (fun _ => Nat)
abbrev GuestPort := Port (Delivery Actor Nat)
abbrev GuestInput := Input (Request Actor Nat) GuestPort

private def placed : Bool → Nat → Actor
  | false => .hidden
  | true => .visible

private theorem own (b : Bool) (n : Nat) : side (placed b n) = b := by cases b <;> rfl

private def ownCells {b : Bool} (s : GuestState b) : Side :=
  ⟨fun n => s.cells ⟨placed b n, own b n⟩, []⟩

private def taskOf (j : Job) : Task Actor Nat := .issue (toDelivery j)

/-- The release guest loop pops a frame, dispatches the recipient if local,
and places the actual children ahead of the saved siblings. The caller waits
at an outbound delivery and a received call has its own return marker. -/
def guestTick (h : Handler) (b : Bool) (s : GuestState b) :
    Tick Event GuestPort (Component.Failure Unit) (GuestState b) :=
  match s.stack with
  | [] => .done s
  | .awaitReturn :: _ => .fail .protocol
  | .sendReturn :: rest => .yield .returned ⟨rest,s.cells⟩
  | .issue d :: rest =>
    if side d.target = b then
      let old := ownCells s
      match WorkStack.dispatch h (placed b) (toCall d) old with
      | none => .fail (.handler ())
      | some (next,sent) => .next (some (d,old.state (number d.target)))
          ⟨sent.map taskOf ++ rest, fun a => next.state (number a.val)⟩
    else .yield (.call d) ⟨.awaitReturn :: rest, s.cells⟩

private theorem placed_number {a : Actor} {b : Bool} (home : side a = b) :
    placed b (number a) = a := by cases a <;> subst b <;> rfl

private theorem old_home {b : Bool} (s : GuestState b) (d : Delivery Actor Nat) (home : side d.target = b) :
    (ownCells s).state (number d.target) = s.cells ⟨d.target,home⟩ := by
  apply congrArg s.cells
  exact Subtype.ext (placed_number home)

private theorem update_home {b : Bool} (s : GuestState b) (d : Delivery Actor Nat)
    (home : side d.target = b) (post : Nat) :
    (fun a : {x // side x = b} =>
      if number a.val = number d.target then post else (ownCells s).state (number a.val)) =
      Function.update s.cells ⟨d.target,home⟩ post := by
  funext a
  by_cases eq : a = ⟨d.target,home⟩
  · subst a; simp
  · have nums : number a.val ≠ number d.target := by
      intro same
      apply eq
      exact Subtype.ext ((placed_number a.property).symm.trans
        ((congrArg (placed b) same).trans (placed_number home)))
    simp only [if_neg nums, Function.update_of_ne eq]
    apply congrArg s.cells
    exact Subtype.ext (placed_number a.property)

private theorem child {a : Actor} (send : Actor × Nat) :
    taskOf (WorkStack.enqueue a send) =
    Task.issue (Component.stamp (some a) ⟨send.1,send.2⟩) := by
  obtain ⟨dest,msg⟩ := send
  cases dest <;> rfl

theorem guestTick_eq (h : Handler) (b : Bool) (s : GuestState b) :
    guestTick h b s = Component.localTick side b (fun a => program h a.val) s := by
  obtain ⟨stack,cells⟩ := s
  cases stack with
  | nil => rfl
  | cons frame rest =>
    cases frame with
    | awaitReturn => rfl
    | sendReturn => rfl
    | issue d =>
      by_cases home : side d.target = b
      · rw [Component.localTick_issue_home _ _ _ _ _ _ home]
        simp only [guestTick, if_pos home, WorkStack.dispatch, toCall,
          placed_number home, old_home _ d home, program]
        cases answer : h d.target (toCall d) (cells ⟨d.target,home⟩) with
        | none => simp [toCall] at answer; simp [answer]
        | some r =>
          simp [toCall] at answer
          simp [answer, List.map_map, Function.comp_def, child, update_home _ d home]
      · rw [Component.localTick_issue_foreign _ _ _ _ _ _ home]
        simp [guestTick, home]

/-- Admission to the local stack. A boundary call in this canonical fragment
has an opposite-placement sender. Its return frame precedes the saved siblings. -/
inductive Enter (b : Bool) : GuestState b → GuestInput → GuestState b → Prop where
  | root {cells r} : side r.target = b →
      Enter b ⟨[],cells⟩ (.start r) ⟨[.issue (Component.stamp none r)],cells⟩
  | incoming {stack cells d a} : d.sender = some a → side a ≠ b → side d.target = b →
      Enter b ⟨stack,cells⟩ (.incoming (.call d)) ⟨.issue d :: .sendReturn :: stack,cells⟩
  | returned {rest cells} :
      Enter b ⟨.awaitReturn :: rest,cells⟩ (.incoming .returned) ⟨rest,cells⟩

private theorem enter_iff {b s i active} : Enter b s i active ↔
    Component.acceptInput (E := Unit) side b s i = .ok active := by
  constructor
  · intro e
    cases e with
    | root home => simp [Component.acceptInput,home]
    | incoming sender away home => simp [Component.acceptInput,sender,home,away]
    | returned => rfl
  · obtain ⟨stack,cells⟩ := s
    cases i with
    | start r =>
      cases stack with
      | nil =>
        by_cases home : side r.target = b
        · simp [Component.acceptInput,home]; rintro rfl; exact .root home
        · simp [Component.acceptInput,home]
      | cons => simp [Component.acceptInput]
    | incoming port =>
      cases port with
      | returned =>
        cases stack with
        | nil => simp [Component.acceptInput]
        | cons frame rest =>
          cases frame <;> simp [Component.acceptInput]
          rintro rfl; exact .returned
      | call d =>
        cases sender : d.sender with
        | none => simp [Component.acceptInput,sender]
        | some a =>
          by_cases home : side d.target = b
          · by_cases same : side a = b
            · simp [Component.acceptInput,sender,home,same]
            · simp [Component.acceptInput,sender,home,same]
              rintro rfl; exact .incoming sender same home
          · simp [Component.acceptInput,sender,home]

/-- One successful release burst, starting with the local ingress rule. -/
def GuestBurst (h : Handler) (b : Bool) (s : GuestState b) (i : GuestInput)
    (events : List Event) (next : Option GuestPort) (u : GuestState b) : Prop :=
  ∃ active, Enter b s i active ∧
    Component.LocalRun (guestTick h b) active (.ok (⟨events,next⟩,u))

theorem guestBurst_loop_iff {h b s i events next u} :
    GuestBurst h b s i events next u ↔
    match Component.acceptInput (E := Unit) side b s i with
    | .error _ => False
    | .ok active => Component.LocalRun (guestTick h b) active (.ok (⟨events,next⟩,u)) := by
  simp only [GuestBurst,enter_iff]
  cases Component.acceptInput (E := Unit) side b s i <;> simp

theorem guestBurst_iff {h b s i events next u} :
    GuestBurst h b s i events next u ↔
    .ok (⟨events,next⟩,u) ∈ Component.saturate (S := fun _ => Nat) side b (fun a => program h a.val) s i := by
  rw [Component.mem_saturate_iff]
  rw [guestBurst_loop_iff]
  cases entry : Component.acceptInput (E := Unit) side b s i with
  | error => simp
  | ok active => simp [funext (guestTick_eq h b)]

end LEE.V041.FlatSplit
