import ComponentWhole
import ComponentSaturation

/-! # Closing a family by local saturation

A constant placement puts all actors under one saturation. The comparison
with the instrumented whole worklist erases cross-side sends and returns while
preserving the actual stamped activations, every cell, and defined failures.
-/
set_option autoImplicit false
namespace LEE.Component

variable {A M O E : Type} {S : A → Type}

private abbrev together (_ : A) := false
private abbrev Coalesced (A M : Type) (S : A → Type) := SideState together false M S

private def localCells (c : Whole.Cells S) : SideCells together false S := fun a => c a.val
private def fullCells (c : SideCells together false S) : Whole.Cells S := fun a => c ⟨a, rfl⟩
private def handlers (h : Handlers A M O E S) : SideHandlers together false M O E S :=
  fun a => h a.val

private def hideClose :
    Except (Failure E) (Burst (Port (Delivery A M)) (Delivery A M × O) × Coalesced A M S) →
    Except (Failure E) (List (Delivery A M × O) × Whole.Cells S)
  | .error e => .error e
  | .ok (burst, q) => .ok (burst.events, fullCells q.cells)

/-- Close a family using saturation itself. A closed completion cannot emit
a port and its final agenda is empty, as the graph comparison below establishes. -/
def close [DecidableEq A] (h : Handlers A M O E S) :
    Open (Request A M) (List (Delivery A M × O)) (Failure E) (Whole.Cells S) := fun c root =>
  Part.map hideClose (saturate together false (handlers h) ⟨[], localCells c⟩ (.start root))

def dropWire : Except (Failure E) (Whole.Trace A M O × Whole.Cells S) →
    Except (Failure E) (List (Delivery A M × O) × Whole.Cells S)
  | .error e => .error e
  | .ok (tr, c) => .ok (tr.events, c)

private def erase : List (Whole.Action A M) → List (Task A M)
  | [] => []
  | .returnToCaller :: rest => erase rest
  | .issue d :: rest => .issue d :: erase rest

private def compress (q : Whole.State A M S) : Coalesced A M S :=
  ⟨erase q.agenda, localCells q.cells⟩

private def pack : Except (Failure E) (Whole.Trace A M O × Whole.Cells S) →
    Except (Failure E) (Burst (Port (Delivery A M)) (Delivery A M × O) × Coalesced A M S)
  | .error e => .error e
  | .ok (tr, c) => .ok (⟨tr.events, none⟩, ⟨[], localCells c⟩)

private theorem pack_prepend (t : Whole.Trace A M O)
    (x : Except (Failure E) (Whole.Trace A M O × Whole.Cells S)) :
    pack (Machine.prepend t x) = prefixBurst t.events (pack x) := by cases x <;> rfl

private theorem hide_pack (x : Except (Failure E) (Whole.Trace A M O × Whole.Cells S)) :
    hideClose (pack x) = dropWire x := by cases x <;> rfl

private theorem erase_children (a : A) (xs : List (Request A M)) (rest : List (Whole.Action A M)) :
    erase (Whole.children a xs ++ rest) = (xs.map (stamp (some a))).map Task.issue ++ erase rest := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons _) ih

private theorem local_update [DecidableEq A] (c : Whole.Cells S) (a : A) (v : S a) :
    localCells (Function.update c a v) = Function.update (localCells c) ⟨a,rfl⟩ v := by
  funext i
  obtain ⟨i, hi⟩ := i
  by_cases eq : i = a
  · subst i
    simp [localCells]
  · have ne : (⟨i,hi⟩ : {x : A // together x = false}) ≠ ⟨a,rfl⟩ :=
      fun e => eq (congrArg Subtype.val e)
    simp [localCells, Function.update_of_ne, eq, ne]

/-- The number of silent routing steps before the next delivery or completion.
A crossing retries at the destination exactly once. -/
private def skips (side : A → Bool) (owner : Bool) : List (Whole.Action A M) → Nat
  | [] => 0
  | .returnToCaller :: rest => skips side (!owner) rest + 1
  | .issue d :: _ => if side d.target = owner then 0 else 1

private def debt (side : A → Bool) (q : Whole.State A M S) := skips side q.owner q.agenda

private theorem compare_step [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (q : Whole.State A M S) :
    match Whole.step side h q with
    | .done f => localTick together false (handlers h) (compress q) = .done ⟨[], localCells f⟩
    | .fail e => localTick together false (handlers h) (compress q) = .fail e
    | .more t n =>
      (t.events = [] ∧ compress q = compress n ∧ debt side n < debt side q) ∨
      ∃ e, t.events = [e] ∧
        localTick together false (handlers h) (compress q) = .next (some e) (compress n) := by
  obtain ⟨owner, agenda, c⟩ := q
  cases agenda with
  | nil => rfl
  | cons act rest =>
    cases act with
    | returnToCaller => exact .inl ⟨rfl, rfl, Nat.lt_succ_self _⟩
    | issue d =>
      by_cases home : side d.target = owner
      · cases hr : h d.target (c d.target) d with
        | error e =>
          simp [Whole.step, home, hr, compress, erase, localTick_issue_home, handlers, localCells]
        | ok pair =>
          obtain ⟨r, v⟩ := pair
          simp only [Whole.step, home, if_pos, hr]
          right
          refine ⟨_, rfl, ?_⟩
          simp [compress, erase, erase_children, localTick_issue_home, handlers, localCells, hr,
                local_update]
      · simp only [Whole.step, if_neg home]
        left
        have there : side d.target = !owner := by cases owner <;> cases v : side d.target <;> simp_all
        exact ⟨trivial, rfl, by simp [debt, skips, home, there]⟩

private theorem no_prefix (v : Except (Failure E) (Burst (Port (Delivery A M)) (Delivery A M × O) ×
    Coalesced A M S)) : prefixBurst [] v = v := by
  cases v with
  | error => rfl
  | ok p => obtain ⟨⟨_, _⟩, _⟩ := p; rfl

private theorem coalesce_run [DecidableEq A] {side : A → Bool} {h : Handlers A M O E S}
    {q out} (run : Machine.Run (Whole.step side h) q out) :
    LocalRun (localTick together false (handlers h)) (compress q) (pack out) := by
  induction run with
  | @fail q e step =>
    have sim := compare_step side h q
    rw [step] at sim
    exact .fail sim
  | @done q f step =>
    have sim := compare_step side h q
    rw [step] at sim
    exact .done sim
  | @more q t next out step _ ih =>
    have sim := compare_step side h q
    rw [step] at sim
    rw [pack_prepend]
    rcases sim with ⟨empty, same, _⟩ | ⟨e, one, next⟩
    · simpa [empty, same, no_prefix] using ih
    · rw [one]
      exact .next next ih

private def Realizes [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (q : Whole.State A M S)
    (result : Except (Failure E) (Burst (Port (Delivery A M)) (Delivery A M × O) × Coalesced A M S)) : Prop :=
  ∃ x, Machine.Run (Whole.step side h) q x ∧ pack x = result

private theorem realize_more [DecidableEq A] {side : A → Bool} {h : Handlers A M O E S}
    {q t q'} (step : Whole.step side h q = .more t q') {out} (tail : Realizes side h q' out) :
    Realizes side h q (prefixBurst t.events out) := by
  obtain ⟨x, run, rfl⟩ := tail
  exact ⟨_, .more step run, pack_prepend _ _⟩

private def Matches [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (q : Whole.State A M S) :
    Tick (Delivery A M × O) (Port (Delivery A M)) (Failure E) (Coalesced A M S) → Prop
  | .done u => Realizes side h q (.ok (⟨[], none⟩, u))
  | .fail e => Realizes side h q (.error e)
  | .yield _ _ => False
  | .next event u => ∃ next, compress next = u ∧
      ∀ out, Realizes side h next out → Realizes side h q (prefixBurst event.toList out)

private theorem matching_step [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (q : Whole.State A M S) :
    Matches side h q (localTick together false (handlers h) (compress q)) := by
  generalize eq : debt side q = n
  induction n using Nat.strong_induction_on generalizing q
  rename_i n ih
  have sim := compare_step side h q
  cases step : Whole.step side h q with
  | fail e =>
    rw [step] at sim
    rw [sim]
    exact ⟨_, .fail step, rfl⟩
  | done f =>
    rw [step] at sim
    rw [sim]
    exact ⟨_, .done step, rfl⟩
  | more t next =>
    rw [step] at sim
    rcases sim with ⟨empty, same, less⟩ | ⟨event, one, advances⟩
    · have nextMatch := ih (debt side next) (eq ▸ less) next rfl
      have silent {out} (r : Realizes side h next out) : Realizes side h q out := by
        simpa [empty, no_prefix] using realize_more step r
      rw [same]
      cases localStep : localTick together false (handlers h) (compress next) with
      | fail | done => rw [localStep] at nextMatch; exact silent nextMatch
      | yield => rw [localStep] at nextMatch; exact nextMatch
      | next ev u =>
        rw [localStep] at nextMatch
        obtain ⟨n', state, tail⟩ := nextMatch
        exact ⟨n', state, fun out r => silent (tail out r)⟩
    · rw [advances]
      exact ⟨next, rfl, fun out tail => by simpa [one] using realize_more step tail⟩

private theorem realize_run [DecidableEq A] (side : A → Bool) {h : Handlers A M O E S}
    {q out} (run : LocalRun (localTick together false (handlers h)) (compress q) out) :
    Realizes side h q out := by
  generalize state : compress q = u at run
  induction run generalizing q with
  | done eq | fail eq | yield eq =>
    have ready := matching_step side h q
    rw [state, eq] at ready
    first | exact ready | exact False.elim ready
  | next eq _ ih =>
    have ready := matching_step side h q
    rw [state, eq] at ready
    obtain ⟨next, representation, tail⟩ := ready
    exact tail _ (ih representation)

/-- Every placement's instrumented single-stack interpreter agrees with closure
by saturation after hiding wire. Equality in `Part` includes defined errors and
absence of a finite outcome, and retains all successful activations and cells. -/
theorem close_eq_whole [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (c : Whole.Cells S) (root : Request A M) :
    close h c root = Part.map dropWire (Whole.execute side h c root) := by
  ext out
  change out ∈ Part.map hideClose _ ↔ _
  rw [Part.mem_map_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨v, saturated, rfl⟩
    have run := (mem_saturate_iff ..).mp saturated
    obtain ⟨w, direct, rfl⟩ := realize_run side (q := Whole.start side c root) run
    exact ⟨w, Machine.mem_eval_iff.mpr direct, (hide_pack w).symm⟩
  · rintro ⟨w, direct, rfl⟩
    have run := coalesce_run (Machine.mem_eval_iff.mp direct)
    exact ⟨_, (mem_saturate_iff ..).mpr run, hide_pack w⟩

end LEE.Component
