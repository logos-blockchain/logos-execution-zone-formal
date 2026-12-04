import ComponentRoutedWhole
import ComponentRoutedFusion

/-! # Distribution of the addressed worklist over isolated leaves

A return frame contributes one local send, one matching wait, and one saved
caller address. Other leaves retain their work and their private cells.
-/
set_option autoImplicit false
namespace LEE.Component.RoutedLEE
open WholeK (Action)
variable {K A M O E : Type} {S : A → Type} [DecidableEq K]

private def work (k owner : K) : List (Action K A M) → List (Task A M)
  | [] => []
  | .issue d :: rest =>
    if k = owner then .issue d :: work k owner rest else work k owner rest
  | .back dst :: rest =>
    if k = owner then .sendReturn :: work k dst rest
    else if k = dst then .awaitReturn :: work k dst rest else work k dst rest

private def callers (k owner : K) : List (Action K A M) → List K
  | [] => []
  | .issue _ :: rest => callers k owner rest
  | .back dst :: rest =>
    if k = owner then dst :: callers k dst rest else callers k dst rest

private def restrict (place : A → K) (k : K) (c : Whole.Cells S) :
    SideCells (member place k) true S := fun a => c a.val

private def shards (place : A → K) (owner : K) (ds : List (Action K A M)) (c : Whole.Cells S) :
    (k : K) → State place k M S :=
  fun k => ⟨⟨work k owner ds, restrict place k c⟩, callers k owner ds⟩

private theorem updateAt {T : K → Type} {owner : K} {s t : (k : K) → T k} {v : T owner}
    (here : v = t owner) (away : ∀ k, k ≠ owner → s k = t k) :
    Function.update s owner v = t := by
  funext k
  by_cases eq : k = owner
  · subst k; simpa using here
  · simpa [Function.update_of_ne eq] using away k eq

private theorem transfer {T : K → Type} {src dst : K}
    {s t : (k : K) → T k} {u : T src} {v : T dst}
    (fromSrc : u = t src) (toDst : v = t dst)
    (away : ∀ k, k ≠ src → k ≠ dst → s k = t k) :
    Function.update (Function.update s src u) dst v = t := by
  apply updateAt toDst
  intro k kd
  by_cases ks : k = src
  · subst k; simpa using fromSrc
  · simpa [Function.update_of_ne ks] using away k ks kd

private theorem work_children (k owner : K) (a : A) (rs : List (Request A M))
    (rest : List (Action K A M)) :
    work k owner (WholeK.children a rs ++ rest) =
      (if k = owner then (rs.map (stamp (some a))).map Task.issue else []) ++ work k owner rest := by
  induction rs with
  | nil => simp [WholeK.children]
  | cons r rs ih => by_cases same : k = owner <;> simp_all [WholeK.children, work]

private theorem callers_children (k owner : K) (a : A) (rs : List (Request A M))
    (rest : List (Action K A M)) :
    callers k owner (WholeK.children a rs ++ rest) = callers k owner rest := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih

variable [DecidableEq A]

private theorem update_home (place : A → K) (k : K) (c : Whole.Cells S)
    (a : A) (v : S a) (home : member place k a = true) :
    Function.update (restrict place k c) ⟨a, home⟩ v =
      restrict place k (Function.update c a v) := by
  funext x
  by_cases same : x.val = a
  · have hx : x = ⟨a, home⟩ := Subtype.ext same
    subst x
    simp [restrict]
  · have ne : x ≠ ⟨a, home⟩ := fun h => same (congrArg Subtype.val h)
    simp [restrict, Function.update_of_ne same, Function.update_of_ne ne]

private theorem update_away (place : A → K) (k : K) (c : Whole.Cells S)
    (a : A) (v : S a) (foreign : place a ≠ k) :
    restrict place k c = restrict place k (Function.update c a v) := by
  funext x
  have ne : x.val ≠ a := by
    intro eq
    have hx : place x.val = k := of_decide_eq_true x.property
    exact foreign (eq ▸ hx)
  simp [restrict, Function.update_of_ne ne]


private def distribute (place : A → K) (q : WholeK.State K A M S) : Ready place M S :=
  ⟨q.owner, shards place q.owner q.agenda q.cells⟩

private theorem distribute_step (place : A → K) (h : Handlers A M O E S)
    (q : WholeK.State K A M S) (valid : WholeK.Valid place q.owner q.agenda) :
    sessionStep place h (distribute place q) =
      (WholeK.step place h q).represent (distribute place) (fun c k => initial place k c) := by
  obtain ⟨k, ds, c⟩ := q
  cases ds with
  | nil =>
    change Machine.Move.done (Function.update (fun i => initial place i c) k (initial place k c)) =
      .done (fun i => initial place i c)
    simp
  | cons a rest =>
    cases a with
    | back dst =>
      have ne : dst ≠ k := valid.1
      simp [sessionStep, distribute, shards, work, callers, localTick, destination, acceptAt,
        acceptInput, Function.update_of_ne ne, ne, enter, WholeK.step, Machine.Move.represent,
        Except.map]
      apply transfer
      · simp [shards]
      · simp [shards]
      · intro i ik idst; simp [shards, work, callers, ik, idst]
    | issue d =>
      by_cases home : place d.target = k
      · have home' : member place k d.target = true := decide_eq_true home
        cases fired : h d.target (c d.target) d with
        | error e =>
          simp [sessionStep, distribute, shards, work, callers, localTick_issue_home,
            restrict, home, home', fired, WholeK.step, Machine.Move.represent]
        | ok pair =>
          obtain ⟨r,v⟩ := pair
          simp [sessionStep, distribute, shards, work, callers, localTick_issue_home, home',
            restrict, home, fired, WholeK.step, Machine.Move.represent, activations]
          apply updateAt
          · simp [shards, work_children, callers_children, update_home, restrict]
          · intro i ne
            have foreign : place d.target ≠ i := by simpa [home] using Ne.symm ne
            simpa [shards, work, work_children, callers_children, callers, ne] using
              update_away place i c d.target v foreign
      · have foreign : member place k d.target ≠ true := by simp [member, home]
        obtain ⟨sender, hs, src⟩ := valid.1.resolve_left home
        obtain ⟨ds, dt, dm⟩ := d
        cases hs
        simp [sessionStep, distribute, shards, work, callers, localTick_issue_foreign, foreign,
          destination, acceptAt, acceptInput, Function.update_of_ne home, member, src, home,
          Ne.symm home, enter, WholeK.step, Machine.Move.represent, Except.map]
        apply transfer
        · simp [shards, work, callers, home, Ne.symm home]
        · simp [shards, work, callers, home]
        · intro i ik idst; simp [shards, work, callers, ik, idst]


omit [DecidableEq A] in
private theorem start_admit (place : A → K) (c : Whole.Cells S) (r : Request A M) :
    acceptAt (E := E) place (place r.target) (initial place (place r.target) c) (.start r) =
      .ok (shards place (place r.target) [.issue (stamp none r)] c (place r.target)) := by
  simp [acceptAt, acceptInput, initial, enter, shards, work, callers, restrict, member, Except.map]
  rfl

omit [DecidableEq A] in
private theorem start_states (place : A → K) (c : Whole.Cells S) (r : Request A M) :
    Function.update (fun k => initial place k c) (place r.target)
      (shards place (place r.target) [.issue (stamp none r)] c (place r.target)) =
      shards place (place r.target) [.issue (stamp none r)] c := by
  apply updateAt rfl
  intro k ne
  simp [shards, work, callers, initial, restrict, ne]
  rfl

private theorem eval_distribute (place : A → K) (h : Handlers A M O E S)
    (c : Whole.Cells S) (r : Request A M) :
    Machine.eval (sessionStep place h) (distribute place (WholeK.start place c r)) =
      Part.map (Machine.mapFinal (fun cells k => initial place k cells)) (WholeK.execute place h c r) := by
  apply Part.ext
  intro out
  rw [Machine.mem_eval_iff, Part.mem_map_iff]
  exact (Machine.run_iff_of_steps (WholeK.step place h) (sessionStep place h)
    (distribute place) (fun cells k => initial place k cells)
    (fun q => WholeK.Valid place q.owner q.agenda) (distribute_step place h)
    (fun valid more => WholeK.step_valid valid more) (WholeK.start_valid place r)).trans
    (exists_congr fun _ => and_congr_left fun _ => Machine.mem_eval_iff.symm)

/-- Observe a whole result through the routed interface. Completion sets each
leaf's work and return stacks to empty and retains all chronological marks. -/
def packWhole (place : A → K) : Machine.Result Empty (Mark K A M O) (Failure E) (Whole.Cells S) →
    Routing.Result (Packet K A M) (Mark K A M O) (Failure E) (States place M S)
  | .error e => .error e
  | .ok (t, cells) => .ok (⟨t.events, none⟩, fun k => initial place k cells)


/-- The partial routed component agrees with the independent one-stack
reference on every outcome, for every placement and initial store. -/
theorem flat_eq_whole (place : A → K) (h : Handlers A M O E S) (c : Whole.Cells S) (r : Request A M) :
    Routing.drive (fun _ => true) (flat place h) (fun k => initial place k c) (rootPacket place r) =
      Part.map (packWhole place) (WholeK.execute place h c r) := by
  rw [rootPacket, drive_eq_session place h _ _ _ (start_admit place c r), start_states]
  change Part.map _ (Machine.eval (sessionStep place h) (distribute place (WholeK.start place c r))) = _
  rw [eval_distribute, Part.map_map]
  apply congrArg (fun f => Part.map f (WholeK.execute place h c r))
  funext out
  cases out with
  | error => rfl
  | ok pair => obtain ⟨t, final⟩ := pair; rfl

end LEE.Component.RoutedLEE
