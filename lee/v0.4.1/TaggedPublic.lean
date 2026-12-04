import TaggedMachine

/-! Tagged PublicMode for a canonical private root. The cursor indexes the
original immutable word. A proven public call trusts its named sender, while
each live callback compares all modeled delivery fields. Rust 834–978. -/
set_option autoImplicit false
namespace LEE.V041.Tagged
open WorkStack

inductive PublicCont where
  | endPublic | endPrivate
  | replay (atRoot : Bool)
  deriving DecidableEq, Repr

abbrev PublicCfg := Config PublicCont Nat
abbrev PublicMove := Move PublicCont Nat Side

def publicDeliver (h : Handler) (word : List Token) (job : Job) (q : PublicCfg) : PublicMove :=
  match job with
  | .pub d => fire h .visible d q
  | .priv d =>
    match word[q.mode]? with
    | some (.toPrivate predicted) =>
      if d.sender.isSome && d == predicted then
        .inr {q with mode := q.mode + 1, stack := .resume (.replay false) :: .resume .endPrivate :: q.stack}
      else .inl (.error (.crossMessageMismatch q.mode))
    | _ => .inl (.error (.boundaryMismatch q.mode))

def publicResume (word : List Token) (c : PublicCont) (q : PublicCfg) : PublicMove :=
  match c with
  | .endPublic | .endPrivate =>
    let expected := if c == .endPublic then Token.endPublic else .endPrivate
    if word[q.mode]? == some expected then .inr {q with mode := q.mode+1}
    else .inl (.error (.boundaryMismatch q.mode))
  | .replay atRoot =>
    match word[q.mode]? with
    | some (.toPublic d) =>
      if d.sender.isSome then
        .inr {q with mode := q.mode+1, stack := .deliver (.pub d) :: .resume .endPublic ::
                               .resume (.replay atRoot) :: q.stack}
      else .inl (.error .missingSender)
    | other =>
      if atRoot || other == some .endPrivate then .inr q
      else .inl (.error (.boundaryMismatch q.mode))

def publicStep (h : Handler) (word : List Token) : PublicCfg → PublicMove :=
  step (publicDeliver h word) (publicResume word)
    (fun s cursor => if cursor = word.length then .ok s else .error .incompleteBoundary)

def publicStart (s : Side) : PublicCfg := ⟨[.resume (.replay true)],s,0⟩

def publicRun (h : Handler) (s : Side) (word : List Token) : Part (Except Error Side) :=
  eval (publicStep h word) (publicStart s)

def publicFuel (n : Nat) (h : Handler) (s : Side) (word : List Token) :=
  fuel (publicStep h word) n (publicStart s)

theorem public_iff_fuel {h s word out} : out ∈ publicRun h s word ↔
    ∃ n, publicFuel n h s word = some out := mem_eval_iff.trans graph_iff_fuel

end LEE.V041.Tagged
