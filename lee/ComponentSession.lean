import ComponentInteraction
import ComponentMachine
import ComponentSaturation

/-! # Fusing local burst saturation and interaction

A ready configuration takes one local scheduler step at a time. A yield transfers
control immediately and checks the peer's input. Silent steps and observations
retain control. The finite graph is compared against the two nested partial
operators, including every defined error.
-/
set_option autoImplicit false
namespace LEE.Component

structure Ready (T : Bool → Type) where
  owner : Bool
  states : PairState T

namespace Ready
variable {T : Bool → Type} {R W O E : Type}

abbrev Ticks (T : Bool → Type) (W O E : Type) := (b : Bool) → T b → Tick O W E (T b)
abbrev Admit (T : Bool → Type) (R W E : Type) := (b : Bool) → T b → Input R W → Except E (T b)

def step (tick : Ticks T W O E) (admit : Admit T R W E) (q : Ready T) :
    Machine.Move W O E (Ready T) (PairState T) :=
  let b := q.owner
  let s := q.states
  match tick b (s b) with
  | .fail e => .fail e
  | .done u => .done (putSide s b u)
  | .next ev u => .more ⟨[], ev.toList⟩ ⟨b, putSide s b u⟩
  | .yield w u =>
    match admit (!b) (s (!b)) (.incoming w) with
    | .error e => .fail e
    | .ok v => .more ⟨[(b,w)], []⟩ ⟨!b, putSide (putSide s b u) (!b) v⟩

def Pending (tick : Ticks T W O E) (admit : Admit T R W E)
    (b : Bool) (i : Input R W) (s : PairState T) (out : Machine.Result W O E (PairState T)) : Prop :=
  match admit b (s b) i with
  | .error e => out = .error e
  | .ok u => Machine.Run (step tick admit) ⟨b, putSide s b u⟩ out

end Ready

variable {A M O E : Type} {S : A → Type}

def sessionStep [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S) :=
  Ready.step (fun b => localTick side b (fun a => h a.val)) (fun b => acceptInput side b)

def sessionEndpoints [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S) :=
  fun b => saturate side b (fun a => h a.val)

namespace Ready
variable {T : Bool → Type} {R W X F : Type}

@[simp] theorem putSide_twice (s : PairState T) (b : Bool) (u v : T b) :
    putSide (putSide s b u) b v = putSide s b v := by
  funext k; cases b <;> cases k <;> simp [putSide]

private abbrev Continuation (T : Bool → Type) (R W X F : Type) :=
  Bool → Input R W → PairState T → Machine.Result W X F (PairState T) → Prop

/-- Relate the result of one local burst to the rest of the interaction. -/
private def After (K : Continuation T R W X F) (b : Bool) (s : PairState T) :
    Except F (Burst W X × T b) → Machine.Result W X F (PairState T) → Prop
  | .error e, out => out = .error e
  | .ok (⟨xs, none⟩, u), out => out = .ok (⟨[],xs⟩, putSide s b u)
  | .ok (⟨xs, some w⟩, u), out => ∃ rest,
      K (!b) (.incoming w) (putSide s b u) rest ∧ out = prependTurn b w xs rest

private theorem after_update (K : Continuation T R W X F) (b) (s : PairState T) (u : T b)
    (a : Except F (Burst W X × T b)) (out) :
    After K b (putSide s b u) a out ↔ After K b s a out := by
  cases a with
  | error => rfl
  | ok pair =>
    obtain ⟨⟨xs,next⟩,v⟩ := pair
    cases next <;> simp [After]

private theorem prepend_events_turn (b : Bool) (w : W) (xs ys : List X)
    (out : Machine.Result W X F (PairState T)) :
    Machine.prepend ⟨[], xs⟩ (prependTurn b w ys out) = prependTurn b w (xs ++ ys) out := by
  cases out with
  | error => rfl
  | ok pair => obtain ⟨t,s⟩ := pair; simp [Machine.prepend, prependTurn, List.append_assoc]

private theorem after_prefix (K : Continuation T R W X F) (b) (s : PairState T)
    (xs : List X) (a : Except F (Burst W X × T b)) (out) :
    After K b s (prefixBurst xs a) out ↔
      ∃ rest, After K b s a rest ∧ out = Machine.prepend ⟨[],xs⟩ rest := by
  cases a with
  | error e => simp [After, prefixBurst, Machine.prepend]
  | ok pair =>
    obtain ⟨⟨ys,next⟩,u⟩ := pair
    cases next with
    | none => simp [After, prefixBurst, Machine.prepend]
    | some w =>
      constructor
      · rintro ⟨rest, tail, rfl⟩
        exact ⟨_, ⟨rest,tail,rfl⟩, (prepend_events_turn _ _ _ _ _).symm⟩
      · rintro ⟨_, ⟨rest,tail,rfl⟩, rfl⟩
        exact ⟨rest,tail,prepend_events_turn _ _ _ _ _⟩

private theorem resume_burst {tick : Ticks T W X F} {admit : Admit T R W F} {b q ans}
    (localRun : LocalRun (tick b) q ans) (s : PairState T) (atOwner : s b = q) {out}
    (after : After (Pending tick admit) b s ans out) : Machine.Run (step tick admit) ⟨b,s⟩ out := by
  induction localRun generalizing s out with
  | done eq =>
    subst out
    exact .done (by simp [step, atOwner, eq])
  | fail eq =>
    subst out
    exact .fail (by simp [step, atOwner, eq])
  | @yield q w q' eq =>
    obtain ⟨rest, tail, rfl⟩ := after
    unfold Pending at tail
    simp only [putSide_other] at tail
    cases ack : admit (!b) (s (!b)) (.incoming w) with
    | error e =>
      rw [ack] at tail; subst rest
      exact .fail (by simp [step, atOwner, eq, ack])
    | ok v =>
      rw [ack] at tail
      have run := Machine.Run.more (q := ⟨b,s⟩) (t := ⟨[(b,w)], []⟩) (step := step tick admit)
        (by simp [step, atOwner, eq, ack]) tail
      cases rest with
      | error => exact run
      | ok pair => obtain ⟨tr,last⟩ := pair; exact run
  | @next q ev q' ans eq _ ih =>
    obtain ⟨rest, next, rfl⟩ := (after_prefix _ _ _ _ _ _).mp after
    exact .more (by simp [step, atOwner, eq])
      (ih (putSide s b q') (by simp) ((after_update _ _ _ _ _ _).mpr next))

private def Graph (p : Endpoints R W X F T) (tick : Ticks T W X F) (admit : Admit T R W F) :=
  ∀ (b : Bool) (q : T b) (i : Input R W) (ans : Except F (Burst W X × T b)),
    ans ∈ p b q i ↔ match admit b q i with
      | .error e => ans = .error e
      | .ok u => LocalRun (tick b) u ans

private theorem pending_of_burst {p : Endpoints R W X F T} {tick admit} (spec : Graph p tick admit)
    {b i s ans out} (member : ans ∈ p b (s b) i)
    (after : After (Pending tick admit) b s ans out) : Pending tick admit b i s out := by
  have localGraph := (spec _ _ _ _).mp member
  unfold Pending
  cases eq : admit b (s b) i with
  | error e => rw [eq] at localGraph; subst ans; exact after
  | ok q =>
    rw [eq] at localGraph
    exact resume_burst localGraph _ (putSide_here _ _ _) ((after_update _ _ _ _ _ _).mpr after)

private theorem Exchange_pending {p : Endpoints R W X F T} {tick admit} (spec : Graph p tick admit)
    {b i s out} (run : Exchange p b i s out) : Pending tick admit b i s out := by
  induction run with
  | reject member => exact pending_of_burst spec member rfl
  | finish member => exact pending_of_burst spec member rfl
  | emit member _ ih => exact pending_of_burst spec member ⟨_, ih, rfl⟩

private theorem exchange_of_burst {p : Endpoints R W X F T} {b i s ans out}
    (member : ans ∈ p b (s b) i) (after : After (Exchange p) b s ans out) : Exchange p b i s out := by
  cases ans with
  | error e => subst out; exact .reject member
  | ok pair =>
    obtain ⟨⟨ev,next⟩,u⟩ := pair
    cases next with
    | none => subst out; exact .finish member
    | some w => obtain ⟨_, tail, rfl⟩ := after; exact .emit member tail

private def Section (p : Endpoints R W X F T) (tick : Ticks T W X F) (q : Ready T)
    (out : Machine.Result W X F (PairState T)) : Prop :=
  ∃ ans, LocalRun (tick q.owner) (q.states q.owner) ans ∧ After (Exchange p) q.owner q.states ans out

private theorem exchange_after_accept {p : Endpoints R W X F T} {tick admit} (spec : Graph p tick admit)
    {b i s a out} (ack : admit b (s b) i = .ok a) (segment : Section p tick ⟨b, putSide s b a⟩ out) :
    Exchange p b i s out := by
  obtain ⟨ans, run, after⟩ := segment
  apply exchange_of_burst (ans := ans)
  · apply (spec _ _ _ _).mpr
    rw [ack]
    simpa using run
  · exact (after_update _ _ _ _ _ _).mp after

/-- Cut a finite session at its first yield, failure or quiescence. A yield obtains
an actual exchange derivation for the peer, including an immediate admission failure. -/
private theorem section_of_session {p : Endpoints R W X F T} {tick admit} (spec : Graph p tick admit)
    {q out} (run : Machine.Run (step tick admit) q out) : Section p tick q out := by
  induction run with
  | @fail q e bad =>
    obtain ⟨b,s⟩ := q
    cases act : tick b (s b) with
    | done | next => simp [step, act] at bad
    | fail e' =>
      simp [step, act] at bad
      subst e
      exact ⟨_, .fail act, rfl⟩
    | yield w u =>
      cases ack : admit (!b) (s (!b)) (.incoming w) with
      | ok => simp [step, act, ack] at bad
      | error e' =>
        simp [step, act, ack] at bad
        subst e
        refine ⟨_, .yield act, .error e', .reject ?_, rfl⟩
        apply (spec _ _ _ _).mpr
        simp [ack]
  | @done q final done =>
    obtain ⟨b,s⟩ := q
    cases act : tick b (s b) with
    | fail | next => simp [step, act] at done
    | done u =>
      simp [step, act] at done
      subst final
      exact ⟨_, .done act, rfl⟩
    | yield w u =>
      cases ack : admit (!b) (s (!b)) (.incoming w) <;> simp [step, act, ack] at done
  | @more q prefixTrace q' out more _ ih =>
    obtain ⟨b,s⟩ := q
    cases act : tick b (s b) with
    | fail | done => simp [step, act] at more
    | next ev u =>
      simp [step, act] at more
      obtain ⟨rfl, rfl⟩ := more
      obtain ⟨ans, localRun, after⟩ := ih
      refine ⟨_, .next act (by simpa using localRun), ?_⟩
      exact (after_prefix _ _ _ _ _ _).mpr ⟨_, (after_update _ _ _ _ _ _).mp after, rfl⟩
    | yield w u =>
      cases ack : admit (!b) (s (!b)) (.incoming w) with
      | error => simp [step, act, ack] at more
      | ok v =>
        simp [step, act, ack] at more
        obtain ⟨rfl, rfl⟩ := more
        have accepted : admit (!b) ((putSide s b u) (!b)) (.incoming w) = .ok v := by simpa using ack
        refine ⟨_, .yield act, out, exchange_after_accept spec accepted ih, ?_⟩
        cases out with
        | error => rfl
        | ok pair => obtain ⟨tr,last⟩ := pair; rfl

private theorem exchange_iff_pending {p : Endpoints R W X F T} {tick admit} (spec : Graph p tick admit)
    {b i s out} : Exchange p b i s out ↔ Pending tick admit b i s out := by
  refine ⟨Exchange_pending spec, ?_⟩
  intro run
  unfold Pending at run
  cases ack : admit b (s b) i with
  | error e =>
    rw [ack] at run
    subst out
    apply Exchange.reject
    apply (spec _ _ _ _).mpr
    simp [ack]
  | ok u =>
    rw [ack] at run
    exact exchange_after_accept spec ack (section_of_session spec run)

end Ready

/-- A session may begin from any endpoint input, including a rejected port.
No partiality, termination or successful-admission assumption is required. -/
theorem exchange_iff_session [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (b : Bool) (i : Input (Request A M) (Port (Delivery A M)))
    (s : PairState (fun b => SideState side b M S)) (out) :
    Exchange (sessionEndpoints side h) b i s out ↔
      match acceptInput (E := E) side b (s b) i with
      | .error e => out = .error e
      | .ok u => Machine.Run (sessionStep side h) ⟨b, putSide s b u⟩ out := by
  let tick := fun b => localTick side b (fun a => h a.val)
  let admit := fun b => acceptInput (E := E) (S := S) (M := M) side b
  have graph : Ready.Graph (sessionEndpoints side h) tick admit := by
    intro owner q input ans
    have localGraph := mem_saturate_iff side owner (fun a => h a.val) q input ans
    cases ack : acceptInput (E := E) side owner q input <;>
      simpa [tick, admit, sessionEndpoints, ack] using localGraph
  have it := Ready.exchange_iff_pending (b := b) (s := s) (i := i) (out := out) graph
  cases ack : acceptInput (E := E) side b (s b) i <;>
    simpa [Ready.Pending, tick, admit, ack, sessionStep] using it

/-- Equality of the successful and rejected finite outcomes of nested saturation
and the ready machine. Absence of a finite outcome agrees in both directions. -/
theorem mem_interact_iff_session [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (s : PairState (fun b => SideState side b M S)) (r : Request A M) (out) :
    out ∈ interact (sessionEndpoints side h) (fun r => side r.target) s r ↔
      match acceptInput (E := E) side (side r.target) (s (side r.target)) (.start r) with
      | .error e => out = .error e
      | .ok u => Machine.Run (sessionStep side h) ⟨side r.target, putSide s (side r.target) u⟩ out := by
  rw [mem_interact_iff]
  have it := exchange_iff_session side h (side r.target) (.start r) s out
  cases ack : acceptInput (E := E) side (side r.target) (s (side r.target)) (.start r) <;>
    simpa [ack] using it

end LEE.Component
