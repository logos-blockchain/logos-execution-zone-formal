import ComponentSession
import ComponentClosed

/-! # Partition of a closed component

The whole worklist is the reference: it computes each child from the handler
that actually ran. The comparison sends calls and returns across the chosen
partition. Its two local states contain independent stacks and disjoint cells.
-/
set_option autoImplicit false
namespace LEE.Component.Partition

open Whole (Action)
variable {A M O E : Type} {S : A → Type}

private def work (b owner : Bool) : List (Action A M) → List (Task A M)
  | [] => []
  | .issue d :: ds =>
    if b = owner then .issue d :: work b owner ds else work b owner ds
  | .returnToCaller :: ds =>
    (if b = owner then .sendReturn else .awaitReturn) :: work b (!owner) ds

private def restrict (side : A → Bool) (b : Bool) (c : Whole.Cells S) : SideCells side b S :=
  fun a => c a.val

def initial (side : A → Bool) (c : Whole.Cells S) :
    PairState (fun b => SideState side b M S) := fun b => ⟨[], restrict side b c⟩

private def shards (side : A → Bool) (owner : Bool) (ds : List (Action A M)) (c : Whole.Cells S) :
    PairState (fun b => SideState side b M S) := fun b => ⟨work b owner ds, restrict side b c⟩

private def distribute (side : A → Bool) (q : Whole.State A M S) :
    Ready (fun b => SideState side b M S) := ⟨q.owner, shards side q.owner q.agenda q.cells⟩

private theorem pair_ext {T : Bool → Type} (b : Bool) {s u : PairState T}
    (active : s b = u b) (peer : s (!b) = u (!b)) : s = u := by
  funext k
  cases b <;> cases k <;> first | exact active | exact peer

private theorem update_pair {T : Bool → Type} {b : Bool} {s t : PairState T} {v : T b}
    (home : v = t b) (peer : s (!b) = t (!b)) : putSide s b v = t :=
  pair_ext b (by simpa using home) (by simpa using peer)

private theorem change_owner {T : Bool → Type} {b : Bool} {s t : PairState T} {v : T b} {w : T (!b)}
    (home : v = t b) (peer : w = t (!b)) : putSide (putSide s b v) (!b) w = t :=
  pair_ext b (by cases b <;> simpa [putSide] using home) (by simpa using peer)

private theorem work_children (b owner : Bool) (a : A) (rs : List (Request A M))
    (rest : List (Action A M)) :
    work b owner (Whole.children a rs ++ rest) =
      (if b = owner then (rs.map (stamp (some a))).map Task.issue else []) ++ work b owner rest := by
  induction rs with
  | nil => simp [Whole.children]
  | cons r rs ih => by_cases eq : b = owner <;> simp_all [Whole.children, work]

private theorem update_home [DecidableEq A] (side : A → Bool) (b) (c : Whole.Cells S)
    (a : A) (value : S a) (home : side a = b) :
    Function.update (restrict side b c) ⟨a, home⟩ value =
      restrict side b (Function.update c a value) := by
  funext x
  by_cases same : x.val = a
  · have hx : x = ⟨a, home⟩ := Subtype.ext same
    subst x
    simp [restrict]
  · have ne : x ≠ ⟨a, home⟩ := fun h => same (congrArg Subtype.val h)
    simp [restrict, Function.update_of_ne same, Function.update_of_ne ne]

private theorem update_foreign [DecidableEq A] (side : A → Bool) (b) (c : Whole.Cells S)
    (a : A) (value : S a) (foreign : side a ≠ b) :
    restrict side b c = restrict side b (Function.update c a value) := by
  funext x
  have ne : x.val ≠ a := fun h => foreign (h ▸ x.property)
  simp [restrict, Function.update_of_ne ne]

private theorem opposite {x y : Bool} (ne : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

private theorem step_distribute [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (q : Whole.State A M S) (valid : Whole.Valid side q.owner q.agenda) :
    sessionStep side h (distribute side q) =
      (Whole.step side h q).represent (distribute side) (initial side) := by
  obtain ⟨b, ds, c⟩ := q
  cases ds with
  | nil =>
    change Machine.Move.done (putSide (initial side c) b (initial side c b)) = .done (initial side c)
    rw [update_pair rfl rfl]
  | cons task rest =>
    cases task with
    | returnToCaller =>
      simp [sessionStep, Ready.step, distribute, shards, work, localTick, acceptInput,
        Whole.step, Machine.Move.represent]
      apply change_owner <;> simp [shards, work]
    | issue d =>
      by_cases home : side d.target = b
      · cases hr : h d.target (c d.target) d with
        | error e =>
          simp [sessionStep, Ready.step, distribute, shards, work, localTick_issue_home,
            restrict, home, hr, Whole.step, Machine.Move.represent]
        | ok pair =>
          obtain ⟨r,s⟩ := pair
          simp [sessionStep, Ready.step, distribute, shards, work, localTick_issue_home,
            restrict, home, hr, Whole.step, Machine.Move.represent]
          apply update_pair
          · simp [shards, work_children, update_home, restrict]
          · have foreign : side d.target ≠ !b := by simp [home]
            simpa [shards, work, work_children] using update_foreign side (!b) c d.target s foreign
      · have dst := opposite home
        obtain ⟨sender, hs, src⟩ := valid.1.resolve_left home
        simp [sessionStep, Ready.step, distribute, shards, work, localTick_issue_foreign,
          acceptInput, home, hs, src, dst, Whole.step, Machine.Move.represent]
        apply change_owner <;> simp [shards, work]

private theorem start_states (side : A → Bool) (c : Whole.Cells S) (r : Request A M) :
    putSide (initial side c) (side r.target)
      ⟨[.issue (stamp none r)], restrict side (side r.target) c⟩ =
      shards side (side r.target) [.issue (stamp none r)] c := by
  apply update_pair <;> simp [shards, initial, work]

/-- Equality in Mathlib's partiality type. Rejections agree as values, divergence
agrees as absence of a value, and successes agree on the exact wire, chronological
activations and all cells. Both local work stacks are empty at completion. -/
theorem partial_partition [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (c : Whole.Cells S) (r : Request A M) :
    interact (sessionEndpoints side h) (fun root => side root.target) (initial side c) r =
      Part.map (Machine.mapFinal (initial side)) (Whole.execute side h c r) := by
  apply Part.ext
  intro out
  rw [mem_interact_iff_session, Part.mem_map_iff]
  have enter : acceptInput (E := E) side (side r.target) (initial side c (side r.target)) (.start r) =
      .ok ⟨[.issue (stamp none r)], restrict side (side r.target) c⟩ := by
    simp [acceptInput, initial]
  rw [enter]
  simp only [start_states]
  let start := Whole.start side c r
  change Machine.Run (sessionStep side h) (distribute side start) out ↔ _
  rw [Machine.run_iff_of_steps (Whole.step side h) (sessionStep side h)
    (distribute side) (initial side) (fun q => Whole.Valid side q.owner q.agenda)
    (step_distribute side h) (fun ok more => Whole.step_valid ok more) (Whole.start_valid side r)]
  simp only [Whole.execute, Machine.mem_eval_iff, start]

private theorem initial_injective (side : A → Bool) :
    Function.Injective (initial (M := M) (S := S) side) := by
  intro x y eq
  funext a
  exact congrArg (fun z => (z (side a)).cells ⟨a, rfl⟩) eq

/-- Success at specified cells and chronological observations can be checked by
two separate plays of the saturated components. The only shared input of those
checks is the exact wire. The sending side alone receives the transaction root. -/
theorem partition_iff [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (c final : Whole.Cells S) (r : Request A M) (w : List (Bool × Port (Delivery A M)))
    (events : List (Delivery A M × O)) :
    let b := side r.target
    let p := sessionEndpoints side h
    .ok (⟨w, events⟩, final) ∈ Whole.execute side h c r ↔
      ∃ left right,
        Plays b (p b) (some (.start r)) (initial side c b) w left (initial side final b) ∧
        Plays (!b) (p (!b)) none (initial side c (!b)) w right (initial side final (!b)) ∧
        events = weave left right := by
  let route := fun root : Request A M => side root.target
  change _ ↔ _
  rw [← mem_interact_ok_iff_plays (route := route) (r := r), partial_partition, Part.mem_map_iff]
  constructor
  · intro run
    exact ⟨_, run, rfl⟩
  · rintro ⟨out, run, eq⟩
    cases out with
    | error => contradiction
    | ok pair =>
      obtain ⟨t, cells⟩ := pair
      change Except.ok (t, initial side cells) = Except.ok (⟨w, events⟩, initial side final) at eq
      obtain ⟨rfl, same⟩ := Prod.mk.inj (Except.ok.inj eq)
      cases initial_injective side same
      exact run

private def observeSplit (side : A → Bool) :
    Machine.Result (Port (Delivery A M)) (Delivery A M × O) (Failure E)
      (PairState (fun b => SideState side b M S)) →
    Except (Failure E) (List (Delivery A M × O) × Whole.Cells S)
  | .error e => .error e
  | .ok (t, q) => .ok (t.events, fun a => (q (side a)).cells ⟨a, rfl⟩)

/-- Close the two saturated sides by interaction and hide the wire. -/
noncomputable def partitioned [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S) :
    Open (Request A M) (List (Delivery A M × O)) (Failure E) (Whole.Cells S) := fun c r =>
  Part.map (observeSplit side)
    (interact (sessionEndpoints side h) (fun root => side root.target) (initial side c) r)

/-- Coalescing all actors and interacting across any binary placement are equal
as partial components, with the same closed observations. -/
theorem closed_partition [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S) :
    close h = partitioned side h := by
  funext c r
  rw [close_eq_whole side h c r, partitioned, partial_partition, Part.map_map]
  apply congrArg (fun f => Part.map f (Whole.execute side h c r))
  funext out
  cases out with
  | error => rfl
  | ok pair => rcases pair with ⟨t, cells⟩; rfl

/-- Reassigning any actors across the two sides preserves the closed component. -/
theorem placement_independent [DecidableEq A] (first second : A → Bool) (h : Handlers A M O E S) :
    partitioned first h = partitioned second h :=
  (closed_partition first h).symm.trans (closed_partition second h)

/-- A closed success is equivalent to two local acceptances of some common
wire. The two plays determine the final state of each actor and together recover
the chronological activations. -/
theorem close_ok_iff_common_wire [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (c final : Whole.Cells S) (r : Request A M) (events : List (Delivery A M × O)) :
    let b := side r.target
    let p := sessionEndpoints side h
    .ok (events, final) ∈ close h c r ↔
      ∃ w left right,
        Plays b (p b) (some (.start r)) (initial side c b) w left (initial side final b) ∧
        Plays (!b) (p (!b)) none (initial side c (!b)) w right (initial side final (!b)) ∧
        events = weave left right := by
  change _ ↔ _
  rw [close_eq_whole side h c r, Part.mem_map_iff]
  constructor
  · rintro ⟨out, run, eq⟩
    cases out with
    | error => contradiction
    | ok pair =>
      obtain ⟨⟨w, seen⟩, cells⟩ := pair
      change Except.ok (seen, cells) = Except.ok (events, final) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
      exact ⟨w, (partition_iff side h c cells r w seen).mp run⟩
  · rintro ⟨w, plays⟩
    exact ⟨.ok (⟨w, events⟩, final), (partition_iff side h c final r w events).mpr plays, rfl⟩

end LEE.Component.Partition
