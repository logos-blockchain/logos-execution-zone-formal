import ComponentCore

/-! # Saturation of an actor family on one side

Each handler sees its own cell and its addressed delivery. Its response contains
unstamped requests. Family dispatch stamps children in emission order. A local
burst stops at its first outgoing port, quiescence, or defined failure.
-/

set_option autoImplicit false
namespace LEE.Component

variable {A M O E : Type} {S : A → Type}

abbrev SideCells (side : A → Bool) (b : Bool) (S : A → Type) :=
  (a : {x // side x = b}) → S a.val

abbrev SideHandlers (side : A → Bool) (b : Bool) (M O E : Type) (S : A → Type) :=
  (a : {x // side x = b}) → Handler A M O E (S a.val)

abbrev AddressedFamily (side : A → Bool) (b : Bool) (M O E : Type) (S : A → Type) :=
  Open (Delivery A M) ((Delivery A M × O) × List (Delivery A M)) (Failure E) (SideCells side b S)

inductive Task (A M : Type) where
  | issue (delivery : Delivery A M)
  | sendReturn
  | awaitReturn
  deriving DecidableEq, Repr

structure SideState (side : A → Bool) (b : Bool) (M : Type) (S : A → Type) where
  stack : List (Task A M)
  cells : SideCells side b S

/-- A family is open on a single addressed delivery. Its result carries the
activation and the freshly stamped children, with only the target's cell updated. -/
def family [DecidableEq A] (side : A → Bool) (b : Bool) (h : SideHandlers side b M O E S) :
    AddressedFamily side b M O E S :=
  fun cells d =>
    if home : side d.target = b then
      let actor : {x // side x = b} := ⟨d.target, home⟩
      (embed (h actor) (cells actor) d).map fun
        | .error e => .error (.handler e)
        | .ok (r, v) => .ok (((d, r.observation), r.children.map (stamp (some d.target))),
            Function.update cells actor v)
    else Part.some (.error .protocol)

theorem family_defined [DecidableEq A] (side : A → Bool) (b : Bool)
    (h : SideHandlers side b M O E S) (c : SideCells side b S) (d : Delivery A M) :
    (family side b h c d).Dom := by
  by_cases home : side d.target = b <;> simp [family, home, embed]

/-- The deterministic local scheduler needs only its own stack and cell family. -/
inductive Tick (X W E Q : Type) where
  | next (event : Option X) (state : Q)
  | yield (port : W) (state : Q)
  | done (state : Q)
  | fail (reason : E)

def acceptInput (side : A → Bool) (b : Bool) (q : SideState side b M S)
    (input : Input (Request A M) (Port (Delivery A M))) : Except (Failure E) (SideState side b M S) :=
  match input with
  | .start root =>
    if q.stack.isEmpty && side root.target == b then
      .ok ⟨[.issue (stamp none root)], q.cells⟩
    else .error .protocol
  | .incoming (.call d) =>
    if side d.target == b && d.sender.any (fun a => side a != b) then
      .ok ⟨.issue d :: .sendReturn :: q.stack, q.cells⟩
    else .error .protocol
  | .incoming .returned =>
    match q.stack with
    | .awaitReturn :: rest => .ok ⟨rest, q.cells⟩
    | _ => .error .protocol

/-- A scheduler tick consults an arbitrary partial family only at a local delivery. -/
def localTickOpen (side : A → Bool) (b : Bool) (f : AddressedFamily side b M O E S)
    (q : SideState side b M S) :
    Part (Tick (Delivery A M × O) (Port (Delivery A M)) (Failure E) (SideState side b M S)) :=
  match q.stack with
  | [] => Part.some (.done q)
  | .awaitReturn :: _ => Part.some (.fail .protocol)
  | .sendReturn :: rest => Part.some (.yield .returned ⟨rest, q.cells⟩)
  | .issue d :: rest =>
    if side d.target = b then
      (f q.cells d).map fun
        | .error e => .fail e
        | .ok ((event, children), cells) =>
          .next (some event) ⟨children.map Task.issue ++ rest, cells⟩
    else Part.some (.yield (.call d) ⟨.awaitReturn :: rest, q.cells⟩)

@[simp] theorem localTickOpen_sendReturn (side : A → Bool) (b : Bool)
    (f : AddressedFamily side b M O E S) (rest : List (Task A M)) (cells : SideCells side b S) :
    localTickOpen side b f ⟨.sendReturn :: rest, cells⟩ = Part.some (.yield .returned ⟨rest, cells⟩) :=
  rfl

private theorem family_tick_defined [DecidableEq A] (side : A → Bool) (b : Bool)
    (h : SideHandlers side b M O E S) (q : SideState side b M S) :
    (localTickOpen side b (family side b h) q).Dom := by
  obtain ⟨stack, cells⟩ := q
  cases stack with
  | nil => trivial
  | cons task rest =>
    cases task with
    | sendReturn | awaitReturn => trivial
    | issue d => by_cases home : side d.target = b <;> simp [localTickOpen, home, family_defined]

def localTick [DecidableEq A] (side : A → Bool) (b : Bool) (h : SideHandlers side b M O E S)
    (q : SideState side b M S) :
    Tick (Delivery A M × O) (Port (Delivery A M)) (Failure E) (SideState side b M S) :=
  (localTickOpen side b (family side b h) q).get (family_tick_defined side b h q)

private theorem family_tick [DecidableEq A] (side : A → Bool) (b : Bool)
    (h : SideHandlers side b M O E S) (q : SideState side b M S) :
    localTickOpen side b (family side b h) q = Part.some (localTick side b h q) := by
  exact Part.eq_some_iff.mpr ⟨_, rfl⟩

theorem localTick_issue_home [DecidableEq A] (side : A → Bool) (b : Bool)
    (h : SideHandlers side b M O E S) (cells : SideCells side b S) (d : Delivery A M)
    (rest : List (Task A M)) (home : side d.target = b) :
    localTick side b h ⟨.issue d :: rest, cells⟩ =
      match h ⟨d.target, home⟩ (cells ⟨d.target, home⟩) d with
      | .error e => .fail (.handler e)
      | .ok (r, s) => .next (some (d, r.observation))
          ⟨(r.children.map (stamp (some d.target))).map Task.issue ++ rest,
           Function.update cells ⟨d.target, home⟩ s⟩ := by
  cases step : h ⟨d.target, home⟩ (cells ⟨d.target, home⟩) d with
  | error e => simp [localTick, localTickOpen, family, home, embed, Mealy.bundle, step]
  | ok r => obtain ⟨r, s⟩ := r; simp [localTick, localTickOpen, family, home, embed, Mealy.bundle, step]

theorem localTick_issue_foreign [DecidableEq A] (side : A → Bool) (b : Bool)
    (h : SideHandlers side b M O E S) (cells : SideCells side b S) (d : Delivery A M)
    (rest : List (Task A M)) (foreign : side d.target ≠ b) :
    localTick side b h ⟨.issue d :: rest, cells⟩ = .yield (.call d) ⟨.awaitReturn :: rest, cells⟩ := by
  simp [localTick, localTickOpen, foreign]

variable {X W F Q : Type}

/-- Prefixing an activation preserves its chronological position. Defined errors
discard prior tentative observations along with the successor state. -/
def prefixBurst (xs : List X) : Except F (Burst W X × Q) → Except F (Burst W X × Q)
  | .error e => .error e
  | .ok (out, q) => .ok (⟨xs ++ out.events, out.next⟩, q)

inductive LocalRun (tick : Q → Tick X W F Q) : Q → Except F (Burst W X × Q) → Prop where
  | done {q q'} : tick q = .done q' → LocalRun tick q (.ok (⟨[], none⟩, q'))
  | yield {q p q'} : tick q = .yield p q' → LocalRun tick q (.ok (⟨[], some p⟩, q'))
  | fail {q e} : tick q = .fail e → LocalRun tick q (.error e)
  | next {q x q' out} : tick q = .next x q' → LocalRun tick q' out →
      LocalRun tick q (prefixBurst x.toList out)

theorem localRun_iff {tick : Q → Tick X W F Q} {q out} :
    LocalRun tick q out ↔
      match tick q with
      | .done q' => out = .ok (⟨[], none⟩, q')
      | .yield p q' => out = .ok (⟨[], some p⟩, q')
      | .fail e => out = .error e
      | .next x q' => ∃ rest, LocalRun tick q' rest ∧ out = prefixBurst x.toList rest := by
  constructor
  · intro run
    cases run with
    | done eq | yield eq | fail eq => simp [eq]
    | next eq tail => exact (by simpa [eq] using ⟨_, tail, rfl⟩)
  · intro after
    cases eq : tick q with
    | done q' => rw [eq] at after; exact after ▸ .done eq
    | yield p q' => rw [eq] at after; exact after ▸ .yield eq
    | fail e => rw [eq] at after; exact after ▸ .fail eq
    | next x q' => rw [eq] at after; obtain ⟨_, tail, rfl⟩ := after; exact .next eq tail

/-- The accumulator belongs to one call to the fixed point. It is absent from
the side's interface and from the hypotheses of `LocalRun`. -/
private def collect (xs : List X) : Tick X W F Q → Except F (Burst W X × Q) ⊕ (List X × Q)
    | .next x q' => .inr (xs ++ x.toList, q')
    | .yield p q' => .inl (.ok (⟨xs, some p⟩, q'))
    | .done q' => .inl (.ok (⟨xs, none⟩, q'))
    | .fail e => .inl (.error e)

attribute [local simp] collect

def saturationStep (side : A → Bool) (b : Bool) (f : AddressedFamily side b M O E S)
    (cursor : List (Delivery A M × O) × SideState side b M S) :=
  (localTickOpen side b f cursor.2).map (collect cursor.1)

private def advance (tick : Q → Tick X W F Q) (q : List X × Q) :=
  Part.some (collect q.1 (tick q.2))

/-- Saturation takes an addressed family as an open component. Its domain requires
all consulted local deliveries to return and the internal burst to be finite. -/
def saturateOpen (side : A → Bool) (b : Bool) (f : AddressedFamily side b M O E S) :
    Open (Input (Request A M) (Port (Delivery A M))) (Burst (Port (Delivery A M)) (Delivery A M × O))
      (Failure E) (SideState side b M S) := fun q input =>
  match acceptInput side b q input with
  | .error e => Part.some (.error e)
  | .ok active => PartialIteration.iterate (saturationStep side b f) ([], active)

def saturate [DecidableEq A] (side : A → Bool) (b : Bool) (h : SideHandlers side b M O E S) :=
  saturateOpen side b (family side b h)

theorem mem_saturateOpen_iff (side : A → Bool) (b : Bool) (f : AddressedFamily side b M O E S)
    (q : SideState side b M S) (input : Input (Request A M) (Port (Delivery A M))) (result) :
    result ∈ saturateOpen side b f q input ↔
      match acceptInput side b q input with
      | .error e => result = .error e
      | .ok active => Iteration (saturationStep side b f) ([], active) result := by
  unfold saturateOpen
  cases acceptInput (E := E) side b q input with
  | error => simp
  | ok => exact mem_fix_iff_iteration

/-- An undefined consulted delivery makes its entire burst undefined, after
any finite sequence of earlier internal steps. No rejection or partial trace is returned. -/
theorem saturateOpen_undefined_of_reaches (side : A → Bool) (b : Bool)
    (f : AddressedFamily side b M O E S) {q active : SideState side b M S}
    {input : Input (Request A M) (Port (Delivery A M))}
    (start : acceptInput (E := E) side b q input = .ok active)
    {d : Delivery A M} {rest : List (Task A M)} {cells : SideCells side b S}
    {xs : List (Delivery A M × O)} (home : side d.target = b) (absent : f cells d = Part.none)
    (reach : Relation.ReflTransGen (fun u v => Sum.inr v ∈ saturationStep side b f u)
      ([], active) (xs, ⟨.issue d :: rest, cells⟩)) :
    saturateOpen side b f q input = Part.none := by
  have same {u v} (path : Relation.ReflTransGen
      (fun x y => Sum.inr y ∈ saturationStep side b f x) u v) :
      PartialIteration.iterate (saturationStep side b f) u =
        PartialIteration.iterate (saturationStep side b f) v := by
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (PFun.fix_fwd_eq edge)
  simp only [saturateOpen, start]
  rw [same reach]
  ext result
  constructor
  · intro defined
    have dom := PFun.dom_of_mem_fix defined
    simp [saturationStep, localTickOpen, home, absent] at dom
  · simp

private theorem saturationStep_family [DecidableEq A] (side : A → Bool) (b : Bool)
    (h : SideHandlers side b M O E S) :
    saturationStep side b (family side b h) = advance (localTick side b h) := by
  funext q
  simp [saturationStep, family_tick, advance]

private theorem prefix_empty (v : Except F (Burst W X × Q)) : prefixBurst [] v = v := by
  cases v with
  | error => rfl
  | ok pair => obtain ⟨⟨_, _⟩, _⟩ := pair; simp [prefixBurst]

private theorem prefix_append (xs ys : List X) (v : Except F (Burst W X × Q)) :
    prefixBurst (xs ++ ys) v = prefixBurst xs (prefixBurst ys v) := by
  cases v with
  | error => rfl
  | ok pair => obtain ⟨_, _⟩ := pair; simp [prefixBurst, List.append_assoc]

private theorem iteration_of_run {tick : Q → Tick X W F Q} {q out}
    (run : LocalRun tick q out) (xs : List X) :
    Iteration (advance tick) (xs, q) (prefixBurst xs out) := by
  induction run generalizing xs with
  | done eq => exact .stop (by simp [advance, eq, prefixBurst])
  | yield eq => exact .stop (by simp [advance, eq, prefixBurst])
  | fail eq => exact .stop (by simp [advance, eq, prefixBurst])
  | @next q x q' out eq _ ih =>
    rw [← prefix_append]
    exact .next (by simp [advance, eq]) (ih (xs ++ x.toList))

private theorem run_of_iteration {tick : Q → Tick X W F Q} {start : List X × Q} {result}
    (run : Iteration (advance tick) start result) :
    ∃ out, LocalRun tick start.2 out ∧ prefixBurst start.1 out = result := by
  induction run with
  | @stop start result last =>
    obtain ⟨xs, q⟩ := start
    cases eq : tick q with
    | next x q' => simp [advance, eq] at last
    | yield p q' =>
      simp [advance, eq] at last
      exact ⟨_, .yield eq, by simp [prefixBurst, last]⟩
    | done q' =>
      simp [advance, eq] at last
      exact ⟨_, .done eq, by simp [prefixBurst, last]⟩
    | fail e =>
      simp [advance, eq] at last
      exact ⟨_, .fail eq, by simp [prefixBurst, last]⟩
  | @next start next result more _ ih =>
    obtain ⟨xs, q⟩ := start
    cases eq : tick q with
    | next x q' =>
      simp [advance, eq] at more
      subst next
      obtain ⟨out, tail, emits⟩ := ih
      exact ⟨_, .next eq tail, by simpa [← prefix_append] using emits⟩
    | _ => simp [advance, eq] at more

/-- Membership includes every finite failure and successful yield/completion.
An infinite sequence of internal next steps has no finite graph witness. -/
theorem mem_saturate_iff [DecidableEq A] (side : A → Bool) (b : Bool)
    (h : SideHandlers side b M O E S) (q : SideState side b M S)
    (input : Input (Request A M) (Port (Delivery A M))) (result) :
    result ∈ saturate side b h q input ↔
      match acceptInput side b q input with
      | .error e => result = .error e
      | .ok active => LocalRun (localTick side b h) active result := by
  rw [saturate, mem_saturateOpen_iff]
  cases acceptInput (E := E) side b q input with
  | error e => rfl
  | ok active =>
    rw [saturationStep_family]
    constructor
    · intro graph
      obtain ⟨out, steps, eq⟩ := run_of_iteration graph
      simpa [← eq, prefix_empty] using steps
    · intro steps
      simpa [prefix_empty] using iteration_of_run steps []

end LEE.Component
