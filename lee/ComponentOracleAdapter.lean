import ComponentClosed
import OracleFrames

/-! # Sender and cell representation for the pending-delivery oracle

The oracle moves the interpreter-stamped sender into its message and gives each
homogeneous cell a dependent tag. Only the addressed actor's tag is admissible.
Every reachable write reinstalls that tag, including repeated calls to an actor.
-/
set_option autoImplicit false
namespace LEE.Component.Oracle

variable {A M O E : Type} {S : A → Type}

def delivery (d : Delivery A M) : Ideal.Delivery A (Option A × M) :=
  ⟨d.target, (d.sender, d.message)⟩

def cells (c : Whole.Cells S) : A → Sigma S := fun a => ⟨a, c a⟩

def handlers [DecidableEq A] (h : Handlers A M O E S) :
    Ideal.Handlers A (Option A × M) O (Failure E) (Sigma S) := fun a cell msg =>
  if tag : cell.1 = a then
    match h a (tag ▸ cell.2) ⟨msg.1, a, msg.2⟩ with
    | .error e => .error (.handler e)
    | .ok (r, s) =>
      .ok (⟨r.observation, (r.children.map (stamp (some a))).map delivery⟩, ⟨a, s⟩)
  else .error .protocol

def encodeActivation (event : Delivery A M × O) : Ideal.Activation A (Option A × M) O :=
  (delivery event.1, event.2)

def encodeResult :
    Except (Failure E) (List (Delivery A M × O) × Whole.Cells S) →
    Except (Failure E) (List (Ideal.Activation A (Option A × M) O) × (A → Sigma S))
  | .error e => .error e
  | .ok (events, c) => .ok (events.map encodeActivation, cells c)

private theorem delivery_injective : Function.Injective (delivery (A := A) (M := M)) := by
  rintro ⟨sender, target, msg⟩ ⟨sender', target', msg'⟩ eq
  simpa [delivery, and_comm, and_assoc, and_left_comm] using eq

private theorem cells_injective : Function.Injective (@cells A S) := by
  intro x y eq
  funext a
  exact eq_of_heq (Sigma.mk.inj (congrFun eq a)).2

theorem encodeResult_injective :
    Function.Injective (encodeResult (S := S) (M := M) (O := O) (E := E)) := by
  have event : Function.Injective (encodeActivation (A := A) (M := M) (O := O)) := by
    rintro ⟨d,o⟩ ⟨d',o'⟩ eq
    obtain ⟨eq, rfl⟩ := Prod.mk.inj eq
    exact Prod.ext (delivery_injective eq) rfl
  intro x y eq
  cases x <;> cases y <;> simp [encodeResult] at eq ⊢
  · exact eq
  · obtain ⟨es, c⟩ := ‹List (Delivery A M × O) × Whole.Cells S›
    rename_i p
    obtain ⟨es', c'⟩ := p
    obtain ⟨obs, states⟩ := eq
    exact Prod.ext (List.map_injective_iff.mpr event obs) (cells_injective states)

private theorem cells_update [DecidableEq A] (c : Whole.Cells S) (a : A) (v : S a) :
    cells (Function.update c a v) =
      fun x => if x = a then ⟨a,v⟩ else cells c x := by
  funext x
  by_cases eq : x = a
  · subst x
    simp [cells]
  · simp [cells, eq, Function.update_of_ne]

private def setup (ds : List (Delivery A M)) (c : Whole.Cells S) : Whole.State A M S :=
  ⟨false, ds.map Whole.Action.issue, c⟩

private theorem handler_step [DecidableEq A] (h : Handlers A M O E S) (c : Whole.Cells S)
    (d : Delivery A M) :
    handlers h (delivery d).target (cells c (delivery d).target) (delivery d).input =
      match h d.target (c d.target) d with
      | .error e => .error (.handler e)
      | .ok (r,s) => .ok (⟨r.observation, (r.children.map (stamp (some d.target))).map delivery⟩,
                          ⟨d.target,s⟩) := by
  obtain ⟨sender, a, m⟩ := d
  cases step : h a (c a) ⟨sender, a, m⟩ <;> simp [handlers, cells, delivery, step]

private abbrev sameSide (_ : A) := false

private theorem issue_step [DecidableEq A] (h : Handlers A M O E S) (c : Whole.Cells S)
    (d : Delivery A M) (ds : List (Delivery A M)) :
    Whole.step sameSide h (setup (d :: ds) c) =
      match h d.target (c d.target) d with
      | .error e => .fail (.handler e)
      | .ok (r,v) => .more ⟨[], [(d,r.observation)]⟩
          (setup (r.children.map (stamp (some d.target)) ++ ds) (Function.update c d.target v)) := by
  cases hr : h d.target (c d.target) d with
  | error => simp [setup, Whole.step, hr]
  | ok pair => obtain ⟨r,v⟩ := pair; simp [setup, Whole.step, Whole.children, hr]

private theorem encode_prepend (d : Delivery A M) (o : O)
    (out : Except (Failure E) (Whole.Trace A M O × Whole.Cells S)) :
    encodeResult (dropWire (Machine.prepend ⟨[],[(d,o)]⟩ out)) =
      Ideal.prefixActivation (delivery d,o) (encodeResult (dropWire out)) := by cases out <;> rfl

private theorem whole_to_flat [DecidableEq A] {h : Handlers A M O E S}
    {ds : List (Delivery A M)} {c : Whole.Cells S} {out}
    (run : Machine.Run (Whole.step sameSide h) (setup ds c) out) :
    Ideal.FlatRun (handlers h) (ds.map delivery) (cells c) (encodeResult (dropWire out)) := by
  generalize state : setup ds c = q at run
  induction run generalizing ds c with
  | fail step =>
    rw [← state] at step
    cases ds with
    | nil => contradiction
    | cons d ds =>
      rw [issue_step] at step
      cases fired : h d.target (c d.target) d with
      | error e =>
        rw [fired] at step
        cases step
        exact .reject (by rw [handler_step, fired])
      | ok p => rw [fired] at step; cases p; contradiction
  | done step =>
    rw [← state] at step
    cases ds with
    | nil => cases step; exact .nil
    | cons d ds =>
      rw [issue_step] at step
      cases fired : h d.target (c d.target) d with
      | error => rw [fired] at step; contradiction
      | ok p => rw [fired] at step; cases p; contradiction
  | more step _ ih =>
    rw [← state] at step
    cases ds with
    | nil => contradiction
    | cons d ds =>
      rw [issue_step] at step
      cases fired : h d.target (c d.target) d with
      | error => rw [fired] at step; contradiction
      | ok p =>
        obtain ⟨r,v⟩ := p
        rw [fired] at step
        cases step
        rw [encode_prepend]
        apply Ideal.FlatRun.cons (r := ⟨r.observation, (r.children.map (stamp (some d.target))).map delivery⟩)
          (s := ⟨d.target, v⟩) (by rw [handler_step, fired])
        simpa [cells_update, delivery] using ih (ds := r.children.map (stamp (some d.target)) ++ ds)
          (c := Function.update c d.target v) rfl

private theorem flat_to_whole [DecidableEq A] {h : Handlers A M O E S}
    {ds : List (Delivery A M)} {c : Whole.Cells S} {out}
    (run : Ideal.FlatRun (handlers h) (ds.map delivery) (cells c) out) :
    ∃ x, Machine.Run (Whole.step sameSide h) (setup ds c) x ∧ encodeResult (dropWire x) = out := by
  generalize jobs : ds.map delivery = work at run
  generalize store : cells c = heap at run
  induction run generalizing ds c with
  | nil =>
    cases ds with
    | nil => exact ⟨_, .done rfl, by rw [← store]; rfl⟩
    | cons => contradiction
  | reject fired =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj jobs
      rw [← store, handler_step] at fired
      cases hr : h d.target (c d.target) d with
      | error e =>
        rw [hr] at fired
        cases fired
        exact ⟨_, .fail (by rw [issue_step, hr]), rfl⟩
      | ok p => rw [hr] at fired; cases p; contradiction
  | cons fired _ ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj jobs
      rw [← store, handler_step] at fired
      cases hr : h d.target (c d.target) d with
      | error => rw [hr] at fired; contradiction
      | ok pair =>
        obtain ⟨r,v⟩ := pair
        rw [hr] at fired
        cases fired
        obtain ⟨x, tail, rfl⟩ := ih (ds := r.children.map (stamp (some d.target)) ++ ds)
          (c := Function.update c d.target v) (by simp) (by rw [cells_update, ← store]; rfl)
        exact ⟨_, .more (by rw [issue_step, hr]) tail, encode_prepend d r.observation x⟩

/-- All oracle results from an encoded initial store are exactly encoded closed
component results. In particular, the wrong-tag branch cannot yield an additional result. -/
theorem flat_iff_close [DecidableEq A] (h : Handlers A M O E S) (c : Whole.Cells S)
    (root : Request A M) (y) :
    Ideal.FlatRun (handlers h) [delivery (stamp none root)] (cells c) y ↔
      ∃ x, x ∈ close h c root ∧ encodeResult x = y := by
  rw [close_eq_whole sameSide]
  constructor
  · intro run
    obtain ⟨x, whole, encoded⟩ := flat_to_whole (ds := [stamp none root]) run
    exact ⟨_, (Part.mem_map_iff ..).mpr ⟨x, Machine.mem_eval_iff.mpr whole, rfl⟩, encoded⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, mem, rfl⟩ := (Part.mem_map_iff ..).mp hx
    exact whole_to_flat (ds := [stamp none root]) (Machine.mem_eval_iff.mp mem)

theorem mem_close_iff_flat [DecidableEq A] (h : Handlers A M O E S) (c : Whole.Cells S)
    (root : Request A M) (out) :
    out ∈ close h c root ↔
      Ideal.FlatRun (handlers h) [delivery (stamp none root)] (cells c) (encodeResult out) := by
  rw [flat_iff_close]
  constructor
  · intro defined
    exact ⟨_, defined, rfl⟩
  · rintro ⟨x, defined, eq⟩
    exact encodeResult_injective eq ▸ defined

end LEE.Component.Oracle
