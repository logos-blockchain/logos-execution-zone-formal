import TaggedMachine

/-! Tagged PrivateMode for a canonical private root. The prediction table is
immutable. Its index advances once per public opening, including empty rows.
Validation and pushing of the entire reversed row precede the first callback.
The tag's stored predictions have a named sender and a witnessed private
target. Here the target placement is encoded by the predicted callback type;
an unnamed or private sender is rejected. Rust 727–831. -/
set_option autoImplicit false
namespace LEE.V041.Tagged
open WorkStack

inductive PrivateCont where
  | endPublic | endPrivate
  deriving DecidableEq, Repr

structure PrivateLocal where
  segment : Nat
  boundary : List Token
  deriving DecidableEq, Repr

abbrev PrivateCfg := Config PrivateCont PrivateLocal
abbrev PrivateMove := Move PrivateCont PrivateLocal (List Token × Side)
abbrev Groups := List (List Call)

def pushPredictions : List Call → List (Item PrivateCont) → Except Error (List (Item PrivateCont))
  | [], s => .ok s
  | d :: ds, s => match d.sender with
    | some (.visible _) => pushPredictions ds (.deliver (.priv d) :: s)
    | _ => .error (.undeclaredSender d.sender)

def privateDeliver (h : Handler) (groups : Groups) (j : Job) (q : PrivateCfg) : PrivateMove :=
  match j with
  | .pub d =>
    match groups[q.mode.segment]? with
    | none => .inl (.error (.missingPredictions q.mode.segment))
    | some row => match pushPredictions row.reverse (.resume .endPublic :: q.stack) with
      | .error e => .inl (.error e)
      | .ok stack => .inr ⟨stack,q.state,⟨q.mode.segment+1,q.mode.boundary ++ [.toPublic d]⟩⟩
  | .priv d =>
    match d.sender with
    | some (.visible _) =>
      fire h .hidden d ⟨.resume .endPrivate :: q.stack,q.state,
          ⟨q.mode.segment,q.mode.boundary ++ [.toPrivate d]⟩⟩
    | _ => fire h .hidden d q

def privateResume (c : PrivateCont) (q : PrivateCfg) : PrivateMove :=
  let tok := match c with | .endPrivate => Token.endPrivate | .endPublic => .endPublic
  .inr {q with mode := {q.mode with boundary := q.mode.boundary ++ [tok]}}

def privateStep (h : Handler) (groups : Groups) : PrivateCfg → PrivateMove :=
  step (privateDeliver h groups) privateResume (fun s m =>
    if groups.length > m.segment then .error .unusedPredictions else .ok (m.boundary,s))

def privateStart (r m : Nat) (s : Side) : PrivateCfg := ⟨[.deliver (.priv ⟨none,r,m⟩)],s,⟨0,[]⟩⟩

def privateRun (h : Handler) (r m : Nat) (s : Side) (groups : Groups) :
    Part (Except Error (List Token × Side)) := eval (privateStep h groups) (privateStart r m s)

def privateFuel (n : Nat) (h : Handler) (r m : Nat) (s : Side) (groups : Groups) :=
  fuel (privateStep h groups) n (privateStart r m s)

theorem private_iff_fuel {h r m s groups out} : out ∈ privateRun h r m s groups ↔
    ∃ n, privateFuel n h r m s groups = some out := mem_eval_iff.trans graph_iff_fuel

private theorem pushed_ok {xs : List Call} {stack done : List (Item PrivateCont)}
    (ok : pushPredictions xs stack = .ok done) :
    (∀ d ∈ xs, FromPublic d) ∧ done = xs.reverse.map (fun d => Item.deliver (.priv d)) ++ stack := by
  induction xs generalizing stack with
  | nil => cases ok; simp
  | cons d ds ih =>
    cases sender : d.sender with
    | none => simp [pushPredictions,sender] at ok
    | some a =>
      cases a with
      | hidden => simp [pushPredictions,sender] at ok
      | visible n =>
        have tail := ih (by simpa only [pushPredictions,sender] using ok)
        refine ⟨?_,by simpa using tail.2⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | xs
        · exact ⟨n,sender⟩
        · exact tail.1 _ xs

private theorem push_valid {xs : List Call} (ok : ∀ d ∈ xs, FromPublic d) (stack : List (Item PrivateCont)) :
    pushPredictions xs stack = .ok (xs.reverse.map (fun d => Item.deliver (.priv d)) ++ stack) := by
  induction xs generalizing stack with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨n,hn⟩ := ok d (by simp)
    simp [pushPredictions,hn,ih (fun d hit => ok d (by simp [hit]))]

theorem push_predictions_iff {row : List Call} {stack result : List (Item PrivateCont)} :
    pushPredictions row.reverse stack = .ok result ↔
    (∀ d ∈ row, FromPublic d) ∧ result = row.map (fun d => .deliver (.priv d)) ++ stack := by
  constructor
  · intro proof; simpa using pushed_ok proof
  · rintro ⟨ok,rfl⟩
    simpa using push_valid (xs := row.reverse) (by simpa using ok) stack

end LEE.V041.Tagged
