import WorkStackCore
import PartialIteration

/-! Common pop/dispatch loop for the three tagged continuations. Rust pops
the last element of a Vec; here the head is the next pop. Pushing a batch in
reverse is an operation in its own right. Tag 34782113, execution_state.rs
343–347, 1202–1239, 1530–1531. -/
set_option autoImplicit false
namespace LEE.V041.Tagged
open WorkStack

inductive Error where
  | handler (actor : Actor)
  | missingPredictions (index : Nat)
  | unusedPredictions
  | undeclaredSender (sender : Option Actor)
  | boundaryMismatch (index : Nat)
  | crossMessageMismatch (index : Nat)
  | incompleteBoundary
  | missingSender
  deriving DecidableEq, Repr

inductive Item (C : Type) where
  | deliver (job : Job)
  | resume (c : C)
  deriving DecidableEq, Repr

def pushBatch {A B : Type} (f : A → B) (xs : List A) (tail : List B) :=
  xs.reverse.foldl (fun stack x => f x :: stack) tail

@[simp] theorem pushBatch_eq {A B : Type} (f : A → B) (xs : List A) (tail : List B) :
    pushBatch f xs tail = xs.map f ++ tail := by simp [pushBatch]

structure Config (C L : Type) where
  stack : List (Item C)
  state : Side
  mode : L

abbrev Move (C L R : Type) := Except Error R ⊕ Config C L

def step {C L R : Type} (deliver : Job → Config C L → Move C L R)
    (resume : C → Config C L → Move C L R) (finish : Side → L → Except Error R)
    (q : Config C L) : Move C L R :=
  match q.stack with
  | [] => .inl (finish q.state q.mode)
  | .deliver j :: rest => deliver j {q with stack := rest}
  | .resume c :: rest => resume c {q with stack := rest}

def fire {C L R : Type} (h : Handler) (place : Nat → Actor) (d : Call) (q : Config C L) :
    Move C L R :=
  match dispatch h place d q.state with
  | none => .inl (.error (.handler (place d.receiver)))
  | some (s, sent) => .inr {q with state := s, stack := pushBatch Item.deliver sent q.stack}

variable {Q R : Type}

inductive Graph (tick : Q → R ⊕ Q) : Q → R → Prop where
  | stop {q r} : tick q = .inl r → Graph tick q r
  | next {q q' r} : tick q = .inr q' → Graph tick q' r → Graph tick q r

def eval (tick : Q → R ⊕ Q) : Q → Part R := PartialIteration.iterate (fun q => Part.some (tick q))

theorem mem_eval_iff {tick : Q → R ⊕ Q} {q r} :
    r ∈ eval tick q ↔ Graph tick q r := by
  constructor
  · intro mem
    exact PFun.fixInduction' (C := fun q => Graph tick q r) mem
      (fun _ e => .stop (by simpa [eq_comm] using e)) (fun _ _ _ e ih => .next (by simpa [eq_comm] using e) ih)
  · intro run
    induction run with
    | stop eq => exact PFun.mem_fix_iff.mpr (.inl (by simp [eq]))
    | next eq _ ih => exact PFun.mem_fix_iff.mpr (.inr ⟨_,by simp [eq],ih⟩)

def fuel (tick : Q → R ⊕ Q) : Nat → Q → Option R
  | 0, _ => none
  | n+1, q => match tick q with
    | .inl r => some r
    | .inr next => fuel tick n next

theorem graph_iff_fuel {tick : Q → R ⊕ Q} {q r} : Graph tick q r ↔ ∃ n, fuel tick n q = some r := by
  constructor
  · intro run
    induction run with
    | stop eq => exact ⟨1,by simp [fuel,eq]⟩
    | next eq _ ih => obtain ⟨n,hn⟩ := ih; exact ⟨n+1,by simp [fuel,eq,hn]⟩
  · rintro ⟨n,out⟩
    induction n generalizing q with
    | zero => cases out
    | succ n ih =>
      cases e : tick q with
      | inl s => simp [fuel,e] at out; subst s; exact .stop e
      | inr t => exact .next e (ih (by simpa [fuel,e] using out))

end LEE.V041.Tagged
