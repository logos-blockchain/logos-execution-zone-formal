import ComponentStability

/-! # A live public cell can change the result or invalidate a prepared wire

A private root calls a public actor. That actor observes and increments its cell
and sends a callback whose message changes at 10. The callback reads the value
already staged by the private root.
-/
set_option autoImplicit false
namespace LEE.Component.Stability.Examples

inductive Message where | root | visit | low | high deriving DecidableEq, Repr
abbrev Cell (_ : Bool) := Nat

def handler : Handlers Bool Message Nat Unit Cell
  | false, n, ⟨none, false, .root⟩ => .ok (⟨n, [⟨true,.visit⟩]⟩, n+1)
  | true, n, ⟨some false, true, .visit⟩ =>
    .ok (⟨n, [⟨false, if n < 10 then .low else .high⟩]⟩, n+1)
  | false, n, ⟨some true, false, _⟩ => .ok (⟨n, []⟩, n+1)
  | _, _, _ => .error ()

def root : Request Bool Message := ⟨false,.root⟩
def visit : Delivery Bool Message := ⟨some false,true,.visit⟩
def callback (m : Message) : Delivery Bool Message := ⟨some true,false,m⟩

def wire (m : Message) : List (Bool × Port (Delivery Bool Message)) :=
  [(false,.call visit),(true,.call (callback m)),(false,.returned),(true,.returned)]

def trace (n : Nat) : Whole.Trace Bool Message Nat :=
  let m := if n < 10 then Message.low else .high
  ⟨wire m, [(stamp none root,0),(visit,n),(callback m,1)]⟩

def head (n : Nat) : Whole.Cells Cell
  | false => 0
  | true => n

def final (n : Nat) : Whole.Cells Cell
  | false => 2
  | true => n+1

private theorem more {q n : Whole.State Bool Message Cell} {t : Whole.Trace Bool Message Nat}
    {out} (step : Whole.step id handler q = .more t n)
    (tail : Machine.Run (Whole.step id handler) n out) :
    Machine.Run (Whole.step id handler) q (Machine.prepend t out) := .more step tail

/-- Actual one-stack executions have seven scheduling steps before completion. -/
theorem root_run (n : Nat) :
    .ok (trace n,final n) ∈ Whole.execute id handler (head n) root := by
  apply Machine.mem_eval_iff.mpr
  have path := more (q := Whole.start id (head n) root) rfl
    (more rfl (more rfl (more rfl (more rfl (more rfl (more rfl (.done rfl)))))))
  convert path using 1
  apply congrArg Except.ok
  apply Prod.ext
  · rfl
  · funext b
    cases b <;> rfl

abbrev endpoints := sessionEndpoints id handler
abbrev startAt (n : Nat) := Partition.initial (M := Message) id (head n)
abbrev finalAt (n : Nat) := Partition.initial (M := Message) id (final n)

private theorem same_private (n : Nat) : startAt n false = startAt 2 false := by
  apply congrArg (SideState.mk [])
  funext a
  have eq : a.val = false := a.property
  change head n a.val = head 2 a.val
  rw [eq]
  rfl

/-- Only the public cell changes from 2 to 4. Both worlds issue the low callback,
the public observation changes from 2 to 4, and its successor changes from 3 to 5. -/
theorem changed_active_public_survives :
    ∃ mine, Plays false (endpoints false) (some (.start root)) (startAt 2 false)
        (wire .low) mine (finalAt 2 false) ∧
      ∃ theirs, Plays true (endpoints true) none (startAt 4 true) (wire .low) theirs
        (finalAt 4 true) ∧ (trace 4).events = weave mine theirs ∧
        (trace 2).events ≠ (trace 4).events ∧ final 2 true ≠ final 4 true := by
  obtain ⟨mine,_,prepared,_,_⟩ :=
    (Partition.partition_iff id handler (head 2) (final 2) root _ _).mp (root_run 2)
  obtain ⟨_,theirs,peer,seen⟩ := (prepared_whole_iff id handler
    (head 2) (head 4) (final 4) root (wire .low) mine (finalAt 2 false)
    (trace 4).events prepared (same_private 4)).mp (root_run 4)
  exact ⟨mine,prepared,theirs,peer,seen,by decide,by decide⟩

/-- At 10 the same actor sends a high callback. No live public play can accept
the previously prepared low wire, even though the high transaction completes. -/
theorem changed_callback_fails :
    (¬ ∃ theirs v, Plays true (endpoints true) none (startAt 10 true) (wire .low) theirs v) ∧
    .ok (trace 10,final 10) ∈ Whole.execute id handler (head 10) root := by
  refine ⟨?_,root_run 10⟩
  rintro ⟨_,_,play⟩
  cases play with
  | receive active =>
    cases active with
    | send emitted _ =>
      obtain ⟨_,_,_,live,_⟩ :=
        (Partition.partition_iff id handler (head 10) (final 10) root _ _).mp (root_run 10)
      change Plays true (endpoints true) none (startAt 10 true) (wire .high) _ _ at live
      cases live with
      | receive activeHigh =>
        cases activeHigh with
        | send other _ => cases Part.mem_unique emitted other

end LEE.Component.Stability.Examples
