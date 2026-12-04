import ComponentMorphism
import PartialFeedback

/-! # Routing the next input of a partial component

Every drive starts by invoking its node. It follows an emitted input while its
predicate holds and concatenates the successful bursts in invocation order.
-/
set_option autoImplicit false
namespace LEE.Component.Routing

abbrev Node (I O E S : Type) := Open I (Burst I O) E S
abbrev Result (I O E S : Type) := Except E (Burst I O × S)
variable {I O E S T : Type}

def prepend (xs : List O) : Result I O E S → Result I O E S
  | .error e => .error e
  | .ok (b,s) => .ok (⟨xs ++ b.events, b.next⟩, s)

inductive Run (keep : I → Bool) (p : Node I O E S) : S → I → Result I O E S → Prop where
  | reject {s i e} : .error e ∈ p s i → Run keep p s i (.error e)
  | finish {s i xs u} : .ok (⟨xs, none⟩, u) ∈ p s i →
      Run keep p s i (.ok (⟨xs, none⟩, u))
  | leave {s i xs j u} : .ok (⟨xs, some j⟩, u) ∈ p s i → keep j = false →
      Run keep p s i (.ok (⟨xs, some j⟩, u))
  | follow {s i xs j u out} : .ok (⟨xs, some j⟩, u) ∈ p s i → keep j = true →
      Run keep p u j out → Run keep p s i (prepend xs out)

private structure Cursor (I O S : Type) where
  state : S
  input : I
  events : List O

private def advance (keep : I → Bool) (xs : List O) :
    Result I O E S → Result I O E S ⊕ Cursor I O S
  | .error e => .inl (.error e)
  | .ok (⟨ys, none⟩, u) => .inl (.ok (⟨xs ++ ys, none⟩, u))
  | .ok (⟨ys, some j⟩, u) =>
    if keep j then .inr ⟨u, j, xs ++ ys⟩ else .inl (.ok (⟨xs ++ ys, some j⟩, u))

private def step (keep : I → Bool) (p : Node I O E S) (q : Cursor I O S) :=
  (p q.state q.input).map (advance keep q.events)

def drive (keep : I → Bool) (p : Node I O E S) : Node I O E S := fun s i =>
  PartialIteration.iterate (step keep p) ⟨s,i,[]⟩

/-- The external port starts with a state and an input. The feedback port
carries the node's next state, the next input, and the marks already emitted. -/
def feedbackPorts (keep : I → Bool) (p : Node I O E S) :
    (S × I) ⊕ (S × I × List O) → Part (Except E ((Burst I O × S) ⊕ (S × I × List O))) :=
  PartialIteration.ports (fun start => (start.1,start.2,[])) fun (s,i,marks) =>
    (step keep p ⟨s,i,marks⟩).map (Sum.map id fun v => (v.state,v.input,v.events))

theorem drive_feedback (keep : I → Bool) (p : Node I O E S) (s : S) (i : I) :
    PartialIteration.feedback (feedbackPorts keep p) (s,i) = drive keep p s i := by
  rw [feedbackPorts,PartialIteration.feedback_ports]
  exact PartialIteration.uniformity (step keep p) _ (fun q => (q.state,q.input,q.events))
    (fun _ => rfl) ⟨s,i,[]⟩

private theorem prepend_nil (v : Result I O E S) : prepend [] v = v := by
  cases v with
  | error => rfl
  | ok pair => obtain ⟨⟨xs,n⟩,s⟩ := pair; rfl

private theorem prepend_append (xs ys : List O) (v : Result I O E S) :
    prepend (xs ++ ys) v = prepend xs (prepend ys v) := by
  cases v with
  | error => rfl
  | ok pair => obtain ⟨b,s⟩ := pair; simp [prepend, List.append_assoc]

private theorem to_iteration {keep : I → Bool} {p : Node I O E S} {s i out}
    (run : Run keep p s i out) (xs : List O) :
    Iteration (step keep p) ⟨s,i,xs⟩ (prepend xs out) := by
  induction run generalizing xs with
  | reject fired => exact .stop (Part.mem_map _ fired)
  | finish fired => exact .stop (Part.mem_map _ fired)
  | leave fired outside =>
    apply Iteration.stop
    simpa [step, advance, outside, prepend] using Part.mem_map (advance keep xs) fired
  | follow fired inside _ ih =>
    rw [← prepend_append]
    apply Iteration.next _ (ih _)
    simpa [step, advance, inside] using Part.mem_map (advance keep xs) fired

private theorem of_iteration {keep : I → Bool} {p : Node I O E S} {u out}
    (run : Iteration (step keep p) u out) :
    ∃ result, Run keep p u.state u.input result ∧ prepend u.events result = out := by
  induction run with
  | @stop u out last =>
    obtain ⟨ans, fired, eq⟩ := (Part.mem_map_iff _).mp last
    cases ans with
    | error e => cases eq; exact ⟨_, .reject fired, rfl⟩
    | ok pair =>
      obtain ⟨⟨xs,n⟩,s⟩ := pair
      cases n with
      | none => cases eq; exact ⟨_, .finish fired, rfl⟩
      | some j =>
        cases test : keep j <;> simp [advance, test] at eq
        exact ⟨_, .leave fired test, eq⟩
  | @next u next out more _ ih =>
    obtain ⟨ans, fired, eq⟩ := (Part.mem_map_iff _).mp more
    cases ans with
    | error => contradiction
    | ok pair =>
      obtain ⟨⟨xs,n⟩,s⟩ := pair
      cases n with
      | none => contradiction
      | some j =>
        cases test : keep j <;> simp [advance, test] at eq
        subst next
        obtain ⟨result, tail, rfl⟩ := ih
        exact ⟨_, .follow fired test tail, (prepend_append _ _ _).symm⟩

theorem mem_drive_iff {keep : I → Bool} {p : Node I O E S} {s i out} :
    out ∈ drive keep p s i ↔ Run keep p s i out := by
  rw [drive, mem_fix_iff_iteration]
  constructor
  · intro r
    obtain ⟨ans, run, eq⟩ := of_iteration r
    simpa [← eq, prepend_nil] using run
  · intro r
    simpa [prepend_nil] using to_iteration r []

theorem drive_hom (keep : I → Bool) (p : Node I O E S) (q : Node I O E T)
    (f : S → T) (law : Commutes f p q) : Commutes f (drive keep p) (drive keep q) := by
  let repr := fun (u : Cursor I O S) => Cursor.mk (f u.state) u.input u.events
  have commutes u : step keep q (repr u) =
      Part.map (Sum.map (mapState f) repr) (step keep p u) := by
    change Part.map (advance keep u.events) (q (f u.state) u.input) = _
    rw [law, step, Part.map_map, Part.map_map]
    apply congrArg (fun k => Part.map k (p u.state u.input))
    funext ans
    cases ans with
    | error => rfl
    | ok pair =>
      obtain ⟨⟨xs,n⟩,s⟩ := pair
      cases n with
      | none => rfl
      | some j => cases test : keep j <;> simp [Function.comp_def, advance, test, mapState, Except.map, repr]
  intro s i
  exact fix_commutes _ _ repr (mapState f) commutes ⟨s,i,[]⟩

private theorem run_congr_on {keep : I → Bool} {p q : Node I O E S}
    (same : ∀ s i, keep i = true → p s i = q s i) {s i out}
    (run : Run keep p s i out) (inside : keep i = true) : Run keep q s i out := by
  induction run with
  | reject fired => exact .reject (same _ _ inside ▸ fired)
  | finish fired => exact .finish (same _ _ inside ▸ fired)
  | leave fired stop => exact .leave (same _ _ inside ▸ fired) stop
  | follow fired stay _ ih => exact .follow (same _ _ inside ▸ fired) stay (ih stay)

private def gate (keep : I → Bool) (p : Node I O E S) : Node I O E S :=
  fun s i => if keep i then p s i else Part.none

private theorem gate_inside (keep : I → Bool) (p : Node I O E S) (s i) (inside : keep i = true) :
    drive keep (gate keep p) s i = drive keep p s i := by
  apply Part.ext
  intro out
  rw [mem_drive_iff, mem_drive_iff]
  constructor <;> intro run <;> apply run_congr_on _ run inside <;>
    intro u j stays <;> simp [gate, stays]

/-- Starting inside this region, the driver never consults the node outside it. -/
theorem drive_hom_on (keep : I → Bool) (p : Node I O E S) (q : Node I O E T)
    (f : S → T) (law : ∀ s i, keep i = true → q (f s) i = Part.map (mapState f) (p s i))
    (s i) (inside : keep i = true) :
    drive keep q (f s) i = Part.map (mapState f) (drive keep p s i) := by
  have restricted : Commutes f (gate keep p) (gate keep q) := by
    intro u j
    cases eq : keep j <;> simp [gate, eq, law u j]
  simpa only [gate_inside _ _ _ _ inside] using drive_hom keep _ _ f restricted s i

theorem drive_never (p : Node I O E S) : drive (fun _ => false) p = p := by
  funext s i
  apply Part.ext
  intro out
  rw [mem_drive_iff]
  constructor
  · intro run
    cases run with
    | reject fired | finish fired | leave fired _ => exact fired
    | follow _ stay _ => contradiction
  · intro fired
    cases out with
    | error => exact .reject fired
    | ok pair =>
      obtain ⟨⟨xs,n⟩,t⟩ := pair
      cases n with
      | none => exact .finish fired
      | some => exact .leave fired rfl

/-- An inner block keeps its entry input for the duration of that block.
Its cursor accumulates events since entry. Earlier blocks' events are retained
separately until an outward yield or a successful result. -/
private structure Block (I O S : Type) where
  entry : I
  earlier : List O
  current : Cursor I O S

private def beginBlock (q : Cursor I O S) : Block I O S :=
  ⟨q.input,q.events,⟨q.state,q.input,[]⟩⟩

private def joinCursor (b : Block I O S) : Cursor I O S :=
  {b.current with events := b.earlier ++ b.current.events}

/-- The outer restart begins a fresh block. The inner restart keeps the
entry that selected its routing predicate, even as the current input changes. -/
private def blockStep (outer : I → Bool) (inner : I → I → Bool) (p : Node I O E S) (b : Block I O S) :
    Part ((Result I O E S ⊕ Block I O S) ⊕ Block I O S) :=
  (step (inner b.entry) p b.current).map (Sum.map
    (fun answer => Sum.map id beginBlock (advance outer b.earlier answer))
    (fun next => {b with current := next}))

private theorem block_result (outer : I → Bool) (inner : I → I → Bool) (p : Node I O E S)
    (q : Cursor I O S) :
    PartialIteration.iterate (blockStep outer inner p) (beginBlock q) =
      (step outer (fun s i => drive (inner i) p s i) q).map (Sum.map id beginBlock) := by
  rw [step,Part.map_map]
  exact fix_commutes (step (inner q.input) p) (blockStep outer inner p)
    (fun next => ⟨q.input,q.events,next⟩)
    (fun answer => Sum.map id beginBlock (advance outer q.events answer)) (fun _ => rfl)
    ⟨q.state,q.input,[]⟩

/-- Forgetting the block boundary concatenates both chronological prefixes.
An inner restart must also be allowed by the outer routing predicate. -/
private theorem flat_block_step (outer : I → Bool) (inner : I → I → Bool) (p : Node I O E S)
    (included : ∀ i j, inner i j = true → outer j = true) (b : Block I O S) :
    step outer p (joinCursor b) = ((blockStep outer inner p b).map PartialIteration.flatten).map
      (Sum.map id joinCursor) := by
  obtain ⟨entry,earlier,⟨s,i,events⟩⟩ := b
  simp only [blockStep,step,joinCursor,Part.map_map]
  congr 1
  funext answer
  cases answer with
  | error => rfl
  | ok pair =>
    obtain ⟨⟨xs,next⟩,u⟩ := pair
    cases next with
    | none => simp [advance,PartialIteration.flatten,Function.comp_def,List.append_assoc]
    | some j =>
      cases stay : inner entry j with
      | true => simp [advance,stay,included entry j stay,PartialIteration.flatten,joinCursor,
          Function.comp_def,List.append_assoc]
      | false =>
        cases next : outer j <;> simp [advance,stay,next,PartialIteration.flatten,joinCursor,beginBlock,
          Function.comp_def,List.append_assoc]

/-- Grouping internal invocations preserves the partial function, including
the chronological events, outward input, final state, rejection, and divergence.
The inner region can depend on the starting input of each block. -/
theorem drive_staged (outer : I → Bool) (inner : I → I → Bool) (p : Node I O E S)
    (included : ∀ i j, inner i j = true → outer j = true) :
    drive outer (fun s i => drive (inner i) p s i) = drive outer p := by
  funext s i
  let q : Cursor I O S := ⟨s,i,[]⟩
  let staged := step outer (fun s i => drive (inner i) p s i)
  let block := blockStep outer inner p
  change PartialIteration.iterate staged q = PartialIteration.iterate (step outer p) q
  calc
    _ = PartialIteration.iterate (PartialIteration.iterate block) (beginBlock q) :=
      (PartialIteration.uniformity staged _ beginBlock (block_result outer inner p) q).symm
    _ = PartialIteration.iterate (fun b => (block b).map PartialIteration.flatten) (beginBlock q) :=
      PartialIteration.codiagonal block (beginBlock q)
    _ = PartialIteration.iterate (step outer p) (joinCursor (beginBlock q)) :=
      (PartialIteration.uniformity _ _ joinCursor (flat_block_step outer inner p included) _).symm
    _ = _ := rfl

end LEE.Component.Routing
