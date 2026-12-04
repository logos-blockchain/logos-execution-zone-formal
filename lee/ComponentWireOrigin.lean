import ComponentInteraction
import ComponentSaturation

/-! # Provenance of calls emitted by a single saturated endpoint

Incoming deliveries may carry a peer sender, but they are queued at a local
target. Every nonlocal delivery on the agenda came from a locally fired actor.
-/
set_option autoImplicit false
namespace LEE.Component.WireOrigin
variable {A M O E : Type} {S : A → Type} {side : A → Bool} {b : Bool}

private def FromHere (side : A → Bool) (b : Bool) (d : Delivery A M) : Prop :=
  ∃ a, d.sender = some a ∧ side a = b

private def Safe (side : A → Bool) (b : Bool) : List (Task A M) → Prop
  | [] => True
  | .issue d :: rest => (side d.target = b ∨ FromHere side b d) ∧ Safe side b rest
  | .sendReturn :: rest | .awaitReturn :: rest => Safe side b rest

private def Origin (side : A → Bool) (b : Bool) : Port (Delivery A M) → Prop
  | .call d => FromHere side b d
  | .returned => True

private theorem stamped {a : A} (home : side a = b) (children : List (Request A M)) {rest}
    (safe : Safe side b rest) :
    Safe side b ((children.map (stamp (some a))).map Task.issue ++ rest) := by
  induction children with
  | nil => exact safe
  | cons child children ih => exact ⟨.inr ⟨a,rfl,home⟩,ih⟩

private theorem enter {q active : SideState side b M S} {i} (safe : Safe side b q.stack)
    (ok : acceptInput (E := E) side b q i = .ok active) : Safe side b active.stack := by
  obtain ⟨stack,c⟩ := q
  cases i with
  | start r =>
    simp only [acceptInput] at ok
    split at ok
    · rename_i valid
      have home : side r.target = b := by simpa using (Bool.and_eq_true_iff.mp valid).2
      cases ok
      exact ⟨.inl home,trivial⟩
    · contradiction
  | incoming port =>
    cases port with
    | call d =>
      simp only [acceptInput] at ok
      split at ok
      · rename_i valid
        have home : side d.target = b := by simpa using (Bool.and_eq_true_iff.mp valid).1
        cases ok
        exact ⟨.inl home,safe⟩
      · contradiction
    | returned =>
      cases stack with
      | nil => contradiction
      | cons task stack => cases task <;> cases ok; exact safe

variable [DecidableEq A]

private theorem tick (h : SideHandlers side b M O E S) (q : SideState side b M S)
    (safe : Safe side b q.stack) :
    match localTick side b h q with
    | .next _ u | .done u => Safe side b u.stack
    | .yield p u => Origin side b p ∧ Safe side b u.stack
    | .fail _ => True := by
  obtain ⟨stack,c⟩ := q
  cases stack with
  | nil => trivial
  | cons task rest =>
    cases task with
    | awaitReturn => trivial
    | sendReturn => exact ⟨trivial,safe⟩
    | issue d =>
      by_cases home : side d.target = b
      · rw [localTick_issue_home _ _ _ _ _ _ home]
        cases fired : h ⟨d.target,home⟩ (c ⟨d.target,home⟩) d with
        | error => trivial
        | ok pair =>
          obtain ⟨r,v⟩ := pair
          exact stamped home r.children safe.2
      · rw [localTick_issue_foreign _ _ _ _ _ _ home]
        exact ⟨safe.1.resolve_left home,safe.2⟩

private theorem run {h : SideHandlers side b M O E S} {q out}
    (steps : LocalRun (localTick side b h) q out) (safe : Safe side b q.stack) :
    match out with
    | .error _ => True
    | .ok (burst,u) => Safe side b u.stack ∧ ∀ p ∈ burst.next, Origin side b p := by
  induction steps with
  | fail => trivial
  | @done q u step =>
    have valid := tick h q safe
    rw [step] at valid
    exact ⟨valid,by simp⟩
  | @yield q p u step =>
    have valid := tick h q safe
    rw [step] at valid
    exact ⟨valid.2,by simpa using valid.1⟩
  | @next q x u result step _ ih =>
    have valid := tick h q safe
    rw [step] at valid
    cases result with
    | error => trivial
    | ok pair => obtain ⟨event,f⟩ := pair; exact ih valid

private theorem sends {h : SideHandlers side b M O E S} {q i ev p u}
    (sent : .ok (⟨ev,some p⟩,u) ∈ saturate side b h q i) (safe : Safe side b q.stack) :
    Origin side b p ∧ Safe side b u.stack := by
  rw [mem_saturate_iff] at sent
  cases start : acceptInput (E := E) side b q i with
  | error => rw [start] at sent; contradiction
  | ok active =>
    rw [start] at sent
    have endState := run sent (enter safe start)
    exact ⟨endState.2 p rfl,endState.1⟩

private theorem play_safe {h : SideHandlers side b M O E S} {i q w xs u}
    (play : Plays b (saturate side b h) i q w xs u) (safe : Safe side b q.stack) :
    ∀ d, (b, Port.call d) ∈ w → FromHere side b d := by
  induction play with
  | idle | finish => simp
  | @receive s p rest xs u _ ih =>
    intro d mem
    rcases List.mem_cons.mp mem with eq | later
    · have impossible := congrArg Prod.fst eq
      cases b <;> contradiction
    · exact ih safe d later
  | @send s i p ev n rest xs u sent _ ih =>
    obtain ⟨origin,after⟩ := sends sent safe
    intro d mem
    rcases List.mem_cons.mp mem with eq | later
    · cases eq; exact origin
    · exact ih after d later

/-- Any call a completed local play sends to its peer has a sender on the
emitting side. The initial cells, input, and peer are unconstrained. -/
theorem outgoing {h : SideHandlers side b M O E S} {i c w xs u}
    (play : Plays b (saturate side b h) i ⟨[],c⟩ w xs u) :
    ∀ d, (b, Port.call d) ∈ w → ∃ a, d.sender = some a ∧ side a = b :=
  play_safe play trivial

end LEE.Component.WireOrigin
