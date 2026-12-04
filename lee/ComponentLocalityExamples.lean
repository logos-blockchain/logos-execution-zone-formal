import ComponentLocality

/-! # A dynamic footprint with a callback and an unvisited account -/
set_option autoImplicit false
namespace LEE.Component.Locality.Examples

inductive Actor where
  | caller | peer | idle
  deriving DecidableEq, Repr

inductive Message where
  | beginCall | query | reply
  deriving DecidableEq, Repr

def side : Actor → Bool
  | .peer => true
  | _ => false

def program : Handlers Actor Message Nat Empty (fun _ => Nat) := fun _ s d =>
  let children : List (Request Actor Message) := match d.message with
    | .beginCall => [⟨.peer,.query⟩]
    | .query => if s = 4 then [⟨.caller,.reply⟩] else []
    | .reply => []
  .ok (⟨s,children⟩,s + 1)

def cells (caller peer idle : Nat) : Actor → Nat
  | .caller => caller
  | .peer => peer
  | .idle => idle

def root : Request Actor Message := ⟨.caller,.beginCall⟩
def query : Delivery Actor Message := ⟨some .caller,.peer,.query⟩
def reply : Delivery Actor Message := ⟨some .peer,.caller,.reply⟩

def callback : Whole.Trace Actor Message Nat :=
  ⟨[(false,.call query),(true,.call reply),(false,.returned),(true,.returned)],
   [(stamp none root,0),(query,4),(reply,1)]⟩

def quiet : Whole.Trace Actor Message Nat :=
  ⟨[(false,.call query),(true,.returned)],[(stamp none root,0),(query,3)]⟩

private theorem event {q n : Whole.State Actor Message (fun _ => Nat)} {x w es f}
    (step : Whole.step side program q = .more ⟨[],[x]⟩ n)
    (tail : Machine.Run (Whole.step side program) n (.ok (⟨w,es⟩,f))) :
    Machine.Run (Whole.step side program) q (.ok (⟨w,x :: es⟩,f)) := .more step tail

private theorem token {q n : Whole.State Actor Message (fun _ => Nat)} {x w es f}
    (step : Whole.step side program q = .more ⟨[x],[]⟩ n)
    (tail : Machine.Run (Whole.step side program) n (.ok (⟨w,es⟩,f))) :
    Machine.Run (Whole.step side program) q (.ok (⟨x :: w,es⟩,f)) := .more step tail

theorem base_run : .ok (callback,cells 2 5 9) ∈ Whole.execute side program (cells 0 4 9) root := by
  apply (Machine.mem_eval_iff (step := Whole.step side program)).mpr
  unfold callback
  repeat' first | apply event rfl | apply token rfl
  apply Machine.Run.done
  apply congrArg Machine.Move.done
  funext a
  cases a <;> rfl

/-- Every value of the idle account survives while the root stages one update
and its callback observes and advances that updated value. -/
theorem idle_can_change (outside : Nat) :
    .ok (callback,cells 2 5 outside) ∈ Whole.execute side program (cells 0 4 outside) root := by
  have replayed := replay base_run (cells 0 4 outside) (by
    intro a visited
    cases a <;> first | rfl | simp [activated, callback, root, stamp, query, reply] at visited)
  have eq : frame (activated callback.events) (cells 2 5 9) (cells 0 4 outside) = cells 2 5 outside := by
    funext a
    cases a <;> rfl
  exact eq ▸ replayed

/-- Changing the descendant's entry cell suppresses its callback. The former
wire is impossible for every proposed final store. -/
theorem changing_peer_changes_wire (outside : Nat) :
    .ok (quiet,cells 1 4 outside) ∈ Whole.execute side program (cells 0 3 outside) root ∧
    ∀ final, .ok (callback,final) ∉ Whole.execute side program (cells 0 3 outside) root := by
  have run : .ok (quiet,cells 1 4 outside) ∈ Whole.execute side program (cells 0 3 outside) root := by
    apply (Machine.mem_eval_iff (step := Whole.step side program)).mpr
    unfold quiet
    repeat' first | apply event rfl | apply token rfl
    apply Machine.Run.done
    apply congrArg Machine.Move.done
    funext a
    cases a <;> rfl
  refine ⟨run,?_⟩
  intro final wrong
  have bad : 2 = 4 := congrArg (fun p => p.1.wire.length) (Except.ok.inj (Part.mem_unique run wrong))
  contradiction

end LEE.Component.Locality.Examples
