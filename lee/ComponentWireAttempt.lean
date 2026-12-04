import ComponentSaturation

/-! # A public endpoint driven by an offered boundary word

The private root leaves the public endpoint waiting. The endpoint receives only
peer calls and returns. While active it runs its ordinary local scheduler, which
can call back out, answer the peer, fail at the head delivery, or run forever.
The cursor counts matched wire tokens. Examining a token never consumes it on
failure. A handler failure therefore reports the offset *after* its ingress.
-/
set_option autoImplicit false
namespace LEE.Component.WireAttempt

variable {A M O E : Type} {S : A → Type}

inductive Kind (A E : Type) where
  | handler (actor : A) (reason : E)
  | missingSender
  | invalidOrigin
  | boundaryMismatch
  | crossMessageMismatch
  | incompleteBoundary
  | protocol
  deriving DecidableEq, Repr

structure Diagnostic (A E : Type) where
  offset : Nat
  kind : Kind A E
  deriving DecidableEq, Repr

inductive Phase where
  | waiting
  | active
  deriving DecidableEq, Repr

abbrev Word (A M : Type) := List (Bool × Port (Delivery A M))

structure Cursor (side : A → Bool) (M O : Type) (S : A → Type) where
  phase : Phase
  machine : SideState side true M S
  remaining : Word A M
  offset : Nat
  events : List (Delivery A M × O)

abbrev Result (side : A → Bool) (M O E : Type) (S : A → Type) :=
  Except (Diagnostic A E) (List (Delivery A M × O) × SideCells side true S)

abbrev Move (side : A → Bool) (M O E : Type) (S : A → Type) :=
  Result side M O E S ⊕ Cursor side M O S

def receive (side : A → Bool) (q : Cursor side M O S) (p : Port (Delivery A M))
    (rest : Word A M) : Move side M O E S :=
  match acceptInput (E := E) side true q.machine (.incoming p) with
  | .ok s => .inr {q with phase := .active, machine := s, remaining := rest, offset := q.offset+1}
  | .error _ => .inl (.error ⟨q.offset, match p with
    | .call d => if d.sender.isNone then .missingSender else .invalidOrigin
    | .returned => .boundaryMismatch⟩)

def wait (side : A → Bool) (q : Cursor side M O S) : Move side M O E S :=
  match q.remaining with
  | (false,.call d) :: rest => receive side q (.call d) rest
  | word =>
    if q.machine.stack.isEmpty then
      if word.isEmpty then .inl (.ok (q.events,q.machine.cells))
      else .inl (.error ⟨q.offset,.incompleteBoundary⟩)
    else match word with
      | (false,.returned) :: rest => receive side q .returned rest
      | _ => .inl (.error ⟨q.offset,.boundaryMismatch⟩)

/-- Compare the port emitted by the public endpoint with the next offered token.
A discrepancy in an otherwise correctly directed call is distinguishable from
expecting a call and seeing a return, the opposite direction, or end of input. -/
def emission [DecidableEq A] [DecidableEq M] (side : A → Bool) (q : Cursor side M O S)
    (p : Port (Delivery A M)) (next : SideState side true M S) : Move side M O E S :=
  let matched (rest : Word A M) : Move side M O E S :=
    .inr {q with phase := .waiting, machine := next, remaining := rest, offset := q.offset+1}
  match p, q.remaining with
  | .returned, (true,.returned) :: rest => matched rest
  | .call actual, (true,.call offered) :: rest =>
    if actual.sender.isSome && decide (actual = offered) then matched rest
    else .inl (.error ⟨q.offset,.crossMessageMismatch⟩)
  | _, _ => .inl (.error ⟨q.offset,.boundaryMismatch⟩)

def step [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (q : Cursor side M O S) : Move side M O E S :=
  match q.phase with
  | .waiting => wait side q
  | .active =>
    match localTick side true h q.machine with
    | .next e s => .inr {q with machine := s, events := q.events ++ e.toList}
    | .yield p s => emission side q p s
    | .done s => if q.remaining.isEmpty then .inl (.ok (q.events,s.cells))
      else .inl (.error ⟨q.offset,.incompleteBoundary⟩)
    | .fail e =>
      let kind : Kind A E := match e, q.machine.stack with
        | .handler reason, .issue d :: _ => .handler d.target reason
        | _, _ => .protocol
      .inl (.error ⟨q.offset,kind⟩)

def start (side : A → Bool) (cells : SideCells side true S) (word : Word A M) :
    Cursor side M O S := ⟨.waiting, ⟨[],cells⟩, word, 0, []⟩

def runFrom [DecidableEq A] [DecidableEq M] (side : A → Bool) (h : SideHandlers side true M O E S) :
    Cursor side M O S → Part (Result side M O E S) := PartialIteration.iterate (fun q => Part.some (step side h q))

def run [DecidableEq A] [DecidableEq M] (side : A → Bool) (h : SideHandlers side true M O E S)
    (cells : SideCells side true S) (word : Word A M) : Part (Result side M O E S) :=
  runFrom side h (start side cells word)

/-- A finite certificate records only the deterministic first move and the rest
of that same attempt; a cursor producing a fault has no continuation. -/
inductive Run [DecidableEq A] [DecidableEq M] (side : A → Bool) (h : SideHandlers side true M O E S) :
    Cursor side M O S → Result side M O E S → Prop where
  | stop {q out} : step side h q = .inl out → Run side h q out
  | next {q q' out} : step side h q = .inr q' → Run side h q' out → Run side h q out

theorem mem_runFrom_iff [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (q out) :
    out ∈ runFrom side h q ↔ Run side h q out := by
  rw [runFrom, mem_fix_iff_iteration]
  constructor
  · intro graph
    induction graph with
    | stop eq => exact .stop (by simpa [eq_comm] using eq)
    | next eq _ ih => exact .next (by simpa [eq_comm] using eq) ih
  · intro graph
    induction graph with
    | stop eq => exact .stop (by simp [eq])
    | next eq _ ih => exact .next (by simp [eq]) ih

theorem mem_run_iff [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (cells word out) :
    out ∈ run side h cells word ↔ Run side h (start side cells word) out :=
  mem_runFrom_iff ..

/-- A continuation either performs internal work or consumes exactly the offered
head. The actual wire suffix and its offset always advance together. -/
def Advances {side : A → Bool} (q v : Cursor side M O S) : Prop :=
  (v.remaining = q.remaining ∧ v.offset = q.offset) ∨
  ∃ t, q.remaining = t :: v.remaining ∧ v.offset = q.offset+1

private theorem unchanged {side : A → Bool} (q : Cursor side M O S) (phase machine events) :
    Advances q {q with phase, machine, events} := .inl ⟨rfl,rfl⟩

private theorem received {side : A → Bool} {q v : Cursor side M O S} {p rest}
    (eq : receive (E := E) side q p rest = .inr v) :
    v.remaining = rest ∧ v.offset = q.offset+1 := by
  unfold receive at eq
  split at eq
  · cases eq; exact ⟨rfl,rfl⟩
  · contradiction

theorem step_advances [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) {q v : Cursor side M O S}
    (eq : step side h q = .inr v) : Advances q v := by
  have consumed {t rest} (hd : q.remaining = t :: rest)
      (state : v.remaining = rest ∧ v.offset = q.offset+1) : Advances q v :=
    .inr ⟨t, state.1 ▸ hd, state.2⟩
  unfold step at eq
  split at eq
  · unfold wait at eq
    split at eq
    · rename_i hd; exact consumed hd (received eq)
    · split at eq
      · split at eq <;> contradiction
      · split at eq
        · rename_i hd; exact consumed hd (received eq)
        · contradiction
  · split at eq
    · cases eq; exact unchanged ..
    · unfold emission at eq
      dsimp only at eq
      split at eq
      · rename_i hd; cases eq; exact .inr ⟨_,by assumption,rfl⟩
      · rename_i hd; split at eq
        · cases eq; exact .inr ⟨_,by assumption,rfl⟩
        · contradiction
      · contradiction
    · split at eq <;> contradiction
    · contradiction

private theorem fault_index [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) {q : Cursor side M O S} {err}
    (eq : step side h q = .inl (.error err)) : err.offset = q.offset := by
  unfold step at eq
  split at eq
  · unfold wait at eq
    split at eq
    · unfold receive at eq; split at eq <;> cases eq; rfl
    · split at eq
      · split at eq <;> cases eq; rfl
      · split at eq
        · unfold receive at eq; split at eq <;> cases eq; rfl
        · cases eq; rfl
  · split at eq
    · contradiction
    · unfold emission at eq
      dsimp only at eq
      split at eq
      · contradiction
      · split at eq <;> cases eq; rfl
      · cases eq; rfl
    · split at eq <;> cases eq; rfl
    · cases eq; rfl

/-- Every reported offset indexes a prefix of the offered word actually
consumed before failure; the full remaining suffix is still available at the
faulting cursor. Internal activations do not advance this offset. -/
theorem fault_at_prefix [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (cells word) {err}
    (fault : .error err ∈ run side h cells word) :
    ∃ (used : Word A M) (q : Cursor side M O S), word = used ++ q.remaining ∧
      err.offset = used.length ∧
      Relation.ReflTransGen (fun u v => step side h u = .inr v) (start side cells word) q ∧
      step side h q = .inl (.error err) := by
  have aux {q out} (r : Run side h q out) (bad : out = .error err)
      (path : Relation.ReflTransGen (fun u v => step side h u = .inr v) (start side cells word) q)
      (xs : Word A M) (hw : word = xs ++ q.remaining) (n : xs.length = q.offset) :
      ∃ (used : Word A M) (v : Cursor side M O S), word = used ++ v.remaining ∧
        err.offset = used.length ∧
        Relation.ReflTransGen (fun u v => step side h u = .inr v) (start side cells word) v ∧
        step side h v = .inl (.error err) := by
    induction r generalizing xs with
    | stop eq =>
      rw [bad] at eq
      exact ⟨xs,_,hw,(fault_index side h eq).trans n.symm,path,eq⟩
    | next eq _ ih =>
      rcases step_advances side h eq with ⟨remaining,offset⟩ | ⟨t,remaining,offset⟩
      · exact ih bad (path.tail eq) xs (by simpa only [remaining] using hw) (n.trans offset.symm)
      · exact ih bad (path.tail eq) (xs ++ [t]) (by simpa [remaining,List.append_assoc] using hw)
          (by simp [offset,n])
  exact aux ((mem_run_iff ..).mp fault) rfl .refl [] rfl rfl

private theorem receive_no_handler (side : A → Bool) (q : Cursor side M O S) (p rest n actor e) :
    receive side q p rest ≠ Sum.inl (.error ⟨n,.handler actor (e : E)⟩) := by
  unfold receive
  split
  · simp
  · cases p with
    | returned => simp
    | call d => by_cases absent : d.sender.isNone <;> simp [absent]

private theorem wait_no_handler (side : A → Bool) (q : Cursor side M O S) (n actor e) :
    wait side q ≠ Sum.inl (.error ⟨n,.handler actor (e : E)⟩) := by
  unfold wait
  split
  · apply receive_no_handler
  · split
    · split <;> simp
    · split
      · apply receive_no_handler
      · simp

private theorem emission_no_handler [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (q : Cursor side M O S) (p v n actor e) :
    emission side q p v ≠ Sum.inl (.error ⟨n,.handler actor (e : E)⟩) := by
  unfold emission
  dsimp only
  split
  · simp
  · split <;> simp
  · simp

/-- The named actor actually refused its addressed delivery on the local cell at
the reachable faulting cursor. Protocol checks cannot manufacture this result. -/
theorem handler_refusal [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (cells word) {n actor e}
    (mem : .error ⟨n,.handler actor e⟩ ∈ run side h cells word) :
    ∃ (q : Cursor side M O S) (d : Delivery A M) (rest : List (Task A M))
      (home : side actor = true),
      Relation.ReflTransGen (fun u v => step side h u = .inr v) (start side cells word) q ∧
      q.offset = n ∧ q.phase = .active ∧ q.machine.stack = .issue d :: rest ∧
      d.target = actor ∧ h ⟨actor,home⟩ (q.machine.cells ⟨actor,home⟩) d = .error e := by
  obtain ⟨_,q,_,_,path,eq⟩ := fault_at_prefix side h cells word mem
  have offset := (fault_index side h eq).symm
  obtain ⟨ph,⟨stack,localCells⟩,remaining,offset',events⟩ := q
  cases ph with
  | waiting => exact (wait_no_handler side _ n actor e eq).elim
  | active =>
    simp only [step] at eq
    split at eq
    · contradiction
    · exact (emission_no_handler side _ _ _ n actor e eq).elim
    · split at eq <;> cases eq
    · rename_i why he
      cases why with
      | protocol => cases eq
      | handler reason =>
        cases stack with
        | nil => cases eq
        | cons task rest =>
          cases task with
          | sendReturn | awaitReturn => cases eq
          | issue d =>
            cases eq
            by_cases home : side d.target = true
            · rw [localTick_issue_home side true h localCells d rest home] at he
              split at he
              · rename_i outcome
                cases he
                exact ⟨_,d,rest,home,path,offset,rfl,rfl,rfl,outcome⟩
              · contradiction
            · rw [localTick_issue_foreign side true h localCells d rest home] at he
              contradiction

/-- A public endpoint that remains inside an invariant and always continues
has no observable outcome, including no spurious incomplete-word diagnostic. -/
theorem undefined_of_invariant [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (P : Cursor side M O S → Prop)
    (continues : ∀ q, P q → ∃ v, step side h q = .inr v ∧ P v) {q} (initial : P q) :
    runFrom side h q = Part.none := by
  apply Part.eq_none_iff.mpr
  intro out mem
  have impossible {v out'} (r : Run side h v out') : ¬ P v := by
    induction r with
    | stop eq =>
      intro inside
      obtain ⟨_,next,_⟩ := continues _ inside
      rw [next] at eq
      contradiction
    | next eq _ ih =>
      intro inside
      obtain ⟨_,next,still⟩ := continues _ inside
      exact ih (Sum.inr.inj (next.symm.trans eq) ▸ still)
  exact impossible ((mem_runFrom_iff ..).mp mem) initial

end LEE.Component.WireAttempt
