import ComponentMorphism

/-! # Interaction of two partial components

A root selects the first recipient. A component may reject, finish, or send a
wire message to its peer. Each finite successful run records the sending side
of every message and every burst's observations in chronological order.
-/
set_option autoImplicit false
namespace LEE.Component

variable {R W O E : Type} {S : Bool → Type}

abbrev Endpoints (R W O E : Type) (S : Bool → Type) :=
  (b : Bool) → Open (Input R W) (Burst W O) E (S b)

abbrev PairState (S : Bool → Type) := (b : Bool) → S b

def putSide (s : PairState S) (b : Bool) (v : S b) : PairState S :=
  Function.update s b v

@[simp] theorem putSide_here (s : PairState S) (b : Bool) (v : S b) :
    putSide s b v b = v := Function.update_self b v s

@[simp] theorem putSide_other (s : PairState S) (b : Bool) (v : S b) :
    putSide s b v (!b) = s (!b) := by cases b <;> simp [putSide]

def prependTurn (b : Bool) (w : W) (events : List O) :
    Except E (Transcript W O × PairState S) → Except E (Transcript W O × PairState S)
  | .error e => .error e
  | .ok (t, s) => .ok (⟨(b,w) :: t.wire, events ++ t.events⟩, s)

/-- Finite exchange graph. A transmitted port is the next participant's actual
input. A rejection discards any tentative preceding observations. -/
inductive Exchange (p : Endpoints R W O E S) :
    Bool → Input R W → PairState S → Except E (Transcript W O × PairState S) → Prop where
  | reject {b i s e} : .error e ∈ p b (s b) i → Exchange p b i s (.error e)
  | finish {b i s events u} : .ok (⟨events, none⟩, u) ∈ p b (s b) i →
      Exchange p b i s (.ok (⟨[], events⟩, putSide s b u))
  | emit {b i s events w u out} : .ok (⟨events, some w⟩, u) ∈ p b (s b) i →
      Exchange p (!b) (.incoming w) (putSide s b u) out →
      Exchange p b i s (prependTurn b w events out)

private structure Turn (R W O : Type) (S : Bool → Type) where
  active : Bool
  input : Input R W
  state : PairState S
  history : Transcript W O

private def Turn.advance (q : Turn R W O S) :
    Except E (Burst W O × S q.active) →
      Except E (Transcript W O × PairState S) ⊕ Turn R W O S
  | .error e => .inl (.error e)
  | .ok (⟨ev, none⟩, u) =>
    .inl (.ok (⟨q.history.wire, q.history.events ++ ev⟩, putSide q.state q.active u))
  | .ok (⟨ev, some w⟩, u) =>
    .inr ⟨!q.active, .incoming w, putSide q.state q.active u,
      ⟨q.history.wire ++ [(q.active,w)], q.history.events ++ ev⟩⟩

private def turnStep (p : Endpoints R W O E S) (q : Turn R W O S) :=
  Part.map q.advance (p q.active (q.state q.active) q.input)

/-- Partial interaction: the deterministic first-return operator has no finite
result for a silent divergent endpoint or an infinite exchange of ports. -/
noncomputable def interact (p : Endpoints R W O E S) (route : R → Bool) :
    Open R (Transcript W O) E (PairState S) := fun s r =>
  PartialIteration.iterate (turnStep p) ⟨route r, .start r, s, ⟨[], []⟩⟩

private def Turn.mapStates {T : Bool → Type} (f : (b : Bool) → S b → T b)
    (q : Turn R W O S) : Turn R W O T := ⟨q.active, q.input, mapCells f q.state, q.history⟩

private theorem Turn.advance_map {T : Bool → Type} (f : (b : Bool) → S b → T b)
    (q : Turn R W O S) (answer : Except E (Burst W O × S q.active)) :
    (q.mapStates f).advance (mapState (f q.active) answer) =
      Sum.map (mapState (mapCells f)) (Turn.mapStates f) (q.advance answer) := by
  cases answer with
  | error => rfl
  | ok pair =>
    obtain ⟨⟨events, next⟩, u⟩ := pair
    cases next <;> simp [Turn.mapStates, Turn.advance, mapState, Except.map, Prod.map, putSide,
      Sum.map, mapCells_update]

/-- Interaction transfers the two endpoint state maps through every turn.
The output contains the exact directed wire and the chronological observations.
Equality in `Part` also covers an undefined endpoint or an infinite exchange. -/
theorem interact_hom {T : Bool → Type} (p : Endpoints R W O E S) (q : Endpoints R W O E T)
    (f : (b : Bool) → S b → T b) (laws : ∀ b, Commutes (f b) (p b) (q b)) (route : R → Bool) :
    Commutes (mapCells f) (interact p route) (interact q route) := by
  have step (u : Turn R W O S) :
      turnStep q (u.mapStates f) =
        Part.map (Sum.map (mapState (mapCells f)) (Turn.mapStates f)) (turnStep p u) := by
    change Part.map (u.mapStates f).advance (q u.active (f u.active (u.state u.active)) u.input) = _
    rw [laws u.active, turnStep, Part.map_map, Part.map_map]
    apply congrArg (fun k => Part.map k (p u.active (u.state u.active) u.input))
    funext answer
    exact u.advance_map f answer
  intro s r
  exact fix_commutes _ _ (Turn.mapStates f) (mapState (mapCells f)) step
    ⟨route r, .start r, s, ⟨[], []⟩⟩

private def addHistory (history : Transcript W O) :
    Except E (Transcript W O × PairState S) → Except E (Transcript W O × PairState S)
  | .error e => .error e
  | .ok (t, s) => .ok (⟨history.wire ++ t.wire, history.events ++ t.events⟩, s)

private theorem addHistory_emit (history : Transcript W O) (b w ev)
    (out : Except E (Transcript W O × PairState S)) :
    addHistory history (prependTurn b w ev out) =
      addHistory ⟨history.wire ++ [(b,w)], history.events ++ ev⟩ out := by
  cases out with
  | error => rfl
  | ok result => rcases result with ⟨t,s⟩; simp [addHistory, prependTurn, List.append_assoc]

private theorem Exchange.iterate {p : Endpoints R W O E S} {b i s out}
    (run : Exchange p b i s out) (history : Transcript W O) :
    Iteration (turnStep p) ⟨b, i, s, history⟩ (addHistory history out) := by
  induction run generalizing history with
  | reject step => exact .stop (Part.mem_map _ step)
  | @finish b i s ev u step =>
    apply Iteration.stop
    simpa only [addHistory, Turn.advance, List.append_nil] using
      Part.mem_map (Turn.advance ⟨b, i, s, history⟩) step
  | emit step _ ih =>
    rw [addHistory_emit]
    exact .next (Part.mem_map _ step) (ih _)

private theorem iteration_exchange {p : Endpoints R W O E S} {q : Turn R W O S} {result}
    (run : Iteration (turnStep p) q result) :
    ∃ out, Exchange p q.active q.input q.state out ∧ result = addHistory q.history out := by
  induction run with
  | @stop q r last =>
    obtain ⟨ans, step, eq⟩ := (Part.mem_map_iff _).mp last
    cases ans with
    | error e =>
      cases eq
      exact ⟨_, .reject step, rfl⟩
    | ok pair =>
      rcases pair with ⟨⟨ev, next⟩, u⟩
      cases next with
      | none =>
        cases eq
        exact ⟨_, .finish step, by simp [addHistory]⟩
      | some w => contradiction
  | @next q q' r sent _ ih =>
    obtain ⟨ans, step, eq⟩ := (Part.mem_map_iff _).mp sent
    cases ans with
    | error e => contradiction
    | ok pair =>
      rcases pair with ⟨⟨ev, next⟩, u⟩
      cases next with
      | none => contradiction
      | some w =>
        cases eq
        obtain ⟨out, tail, result⟩ := ih
        exact ⟨_, .emit step tail, result.trans (addHistory_emit _ _ _ _ out).symm⟩

theorem mem_interact_iff {p : Endpoints R W O E S} {route : R → Bool} {r s out} :
    out ∈ interact p route s r ↔ Exchange p (route r) (.start r) s out := by
  rw [interact, mem_fix_iff_iteration]
  constructor
  · intro run
    obtain ⟨ans, exchange, rfl⟩ := iteration_exchange run
    cases ans with
    | error => exact exchange
    | ok pair => rcases pair with ⟨t, u⟩; exact exchange
  · intro exchange
    have run := exchange.iterate ⟨[], []⟩
    cases out with
    | error => exact run
    | ok pair => rcases pair with ⟨t,u⟩; exact run

/-- One endpoint reads the shared word and its own local state. A waiting endpoint
may stop at the end of the word. An active endpoint must obtain a genuine finishing
burst, even for an empty word. Each local chunk is one burst's actual observations. -/
inductive Plays {T : Type} (b : Bool) (p : Open (Input R W) (Burst W O) E T) :
    Option (Input R W) → T → List (Bool × W) → List (List O) → T → Prop where
  | idle {s} : Plays b p none s [] [] s
  | receive {s w rest chunks u} : Plays b p (some (.incoming w)) s rest chunks u →
      Plays b p none s ((!b,w) :: rest) chunks u
  | finish {s i ev u} : .ok (⟨ev, none⟩, u) ∈ p s i →
      Plays b p (some i) s [] [ev] u
  | send {s i w ev next rest chunks u} : .ok (⟨ev, some w⟩, next) ∈ p s i →
      Plays b p none next rest chunks u →
      Plays b p (some i) s ((b,w) :: rest) (ev :: chunks) u

/-- Merge the independently obtained burst observations in alternating-turn order. -/
def weave {O : Type} (a b : List (List O)) : List O :=
  match a with
  | [] => b.flatten
  | ev :: rest => ev ++ weave b rest
termination_by a.length + b.length
decreasing_by simp_wf; omega

private def Projects (p : Endpoints R W O E S) (b : Bool) (i : Input R W)
    (s : PairState S) (tr : Transcript W O) (u : PairState S) : Prop :=
  ∃ mine theirs,
    Plays b (p b) (some i) (s b) tr.wire mine (u b) ∧
    Plays (!b) (p (!b)) none (s (!b)) tr.wire theirs (u (!b)) ∧
    tr.events = weave mine theirs

private theorem Exchange.project {p : Endpoints R W O E S} {b i s out}
    (run : Exchange p b i s out) : ∀ {tr u}, out = .ok (tr,u) → Projects p b i s tr u := by
  induction run with
  | reject => intro _ _ eq; contradiction
  | @finish b i s events u step =>
    intro tr after eq
    cases eq
    refine ⟨[events], [], ?_, ?_, by simp [weave]⟩
    · simpa using Plays.finish (b := b) step
    · simpa using (Plays.idle (b := !b) (p := p (!b)) (s := s (!b)))
  | @emit b i s ev w u out step _ ih =>
    intro tr final eq
    cases out with
    | error => contradiction
    | ok pair =>
      rcases pair with ⟨tail, after⟩
      cases eq
      obtain ⟨active, passive, left, right, obs⟩ := ih rfl
      cases b <;> (
        simp [putSide] at left right
        exact ⟨ev :: passive, active, .send step right, .receive left,
          by simp [weave, obs]⟩)

private theorem active_end {T : Type} {b : Bool} {p : Open (Input R W) (Burst W O) E T}
    {i s chunks u} (run : Plays b p (some i) s [] chunks u) :
    ∃ ev, chunks = [ev] ∧ .ok (⟨ev, none⟩, u) ∈ p s i := by
  cases run with
  | finish step => exact ⟨_, rfl, step⟩

private theorem waiting_end {T : Type} {b : Bool} {p : Open (Input R W) (Burst W O) E T}
    {s chunks u} (run : Plays b p none s [] chunks u) : chunks = [] ∧ u = s := by
  cases run; exact ⟨rfl, rfl⟩

private theorem active_head {T : Type} {b tag : Bool} {p : Open (Input R W) (Burst W O) E T}
    {i s w rest chunks u} (run : Plays b p (some i) s ((tag,w)::rest) chunks u) :
    tag = b ∧ ∃ ev next mine, chunks = ev :: mine ∧ .ok (⟨ev, some w⟩, next) ∈ p s i ∧
      Plays b p none next rest mine u := by
  cases run with
  | send step tail => exact ⟨rfl, _, _, _, rfl, step, tail⟩

private theorem waiting_head {T : Type} {b tag : Bool} {p : Open (Input R W) (Burst W O) E T}
    {s w rest chunks u} (run : Plays b p none s ((tag,w)::rest) chunks u) :
    Plays b p (some (.incoming w)) s rest chunks u := by
  cases run with
  | receive tail => exact tail

private theorem join_plays {p : Endpoints R W O E S} (wire : List (Bool × W))
    {b i s final mine theirs}
    (left : Plays b (p b) (some i) (s b) wire mine (final b))
    (right : Plays (!b) (p (!b)) none (s (!b)) wire theirs (final (!b))) :
    Exchange p b i s (.ok (⟨wire, weave mine theirs⟩, final)) := by
  induction wire generalizing b i s mine theirs with
  | nil =>
    obtain ⟨ev, rfl, step⟩ := active_end left
    obtain ⟨rfl, peer⟩ := waiting_end right
    have same : putSide s b (final b) = final := by
      funext tag
      cases b <;> cases tag <;> simp [putSide] <;> exact peer.symm
    simpa [weave, same] using Exchange.finish (p := p) (s := s) step
  | cons header rest ih =>
    rcases header with ⟨tag, w⟩
    obtain ⟨rfl, ev, next, mine, rfl, step, waiting⟩ := active_head left
    have ready := waiting_head right
    have tail := ih (b := !tag) (i := .incoming w) (s := putSide s tag next)
      (mine := theirs) (theirs := mine) (by simpa using ready)
      (by cases tag <;> simpa [putSide] using waiting)
    simpa [prependTurn, weave] using Exchange.emit step tail

/-- Exact successful transcript and final state. The endpoints' local acceptance
predicates share only the wire: chronological observations are recovered by the
fixed turn order, with no shared per-turn execution witness. -/
theorem mem_interact_ok_iff_plays {p : Endpoints R W O E S} {route : R → Bool} {r s u}
    {wire : List (Bool × W)} {events : List O} :
    .ok (⟨wire,events⟩, u) ∈ interact p route s r ↔
      ∃ mine theirs,
        Plays (route r) (p (route r)) (some (.start r)) (s (route r)) wire mine (u (route r)) ∧
        Plays (!(route r)) (p (!(route r))) none (s (!(route r))) wire theirs (u (!(route r))) ∧
        events = weave mine theirs := by
  rw [mem_interact_iff]
  constructor
  · intro run; exact run.project rfl
  · rintro ⟨_, _, left, right, rfl⟩
    exact join_plays _ left right

/-- With observations hidden, the two existential local plays are independent
predicates even at the quantifier level. Every wire port is sent and received. -/
theorem mem_interact_wire_iff {p : Endpoints R W O E S} {route : R → Bool} {r s u}
    {wire : List (Bool × W)} :
    (∃ events, .ok (⟨wire,events⟩, u) ∈ interact p route s r) ↔
      (∃ mine, Plays (route r) (p (route r)) (some (.start r)) (s (route r)) wire mine (u (route r))) ∧
      (∃ theirs, Plays (!(route r)) (p (!(route r))) none (s (!(route r))) wire theirs (u (!(route r)))) := by
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨mine, theirs, left, right, _⟩ := mem_interact_ok_iff_plays.mp run
    exact ⟨⟨mine,left⟩, ⟨theirs,right⟩⟩
  · rintro ⟨⟨mine,left⟩, ⟨theirs,right⟩⟩
    exact ⟨_, mem_interact_ok_iff_plays.mpr ⟨mine,theirs,left,right,rfl⟩⟩

/-- The empty wire requires a finishing burst by the selected endpoint. The peer
does not receive any input and therefore keeps its starting state. -/
theorem empty_wire_iff {p : Endpoints R W O E S} {route : R → Bool} {r s u} {events : List O} :
    .ok (⟨[],events⟩, u) ∈ interact p route s r ↔
      .ok (⟨events,none⟩, u (route r)) ∈ p (route r) (s (route r)) (.start r) ∧
        u (!(route r)) = s (!(route r)) := by
  rw [mem_interact_ok_iff_plays]
  constructor
  · rintro ⟨_, _, left, right, trace⟩
    obtain ⟨ev, rfl, finished⟩ := active_end left
    obtain ⟨rfl, peer⟩ := waiting_end right
    simp [weave] at trace
    exact ⟨trace ▸ finished, peer⟩
  · rintro ⟨finished, peer⟩
    exact ⟨[events], [], .finish finished, peer.symm ▸ Plays.idle, by simp [weave]⟩

end LEE.Component
