import TaggedWhole
import TaggedPublic
import TaggedPrivate

/-! The exact eight tokens and the tagged first public mismatch in the nested
two-sibling case are executed without using an ideal component or split scan. -/
set_option autoImplicit false
namespace LEE.V041.Tagged.Checks
open WorkStack

def blank : Side := ⟨fun _ => 0,[]⟩
def outer : Call := ⟨some (.hidden 0),0,1⟩
def first : Call := ⟨some (.visible 0),1,2⟩
def inner : Call := ⟨some (.hidden 1),0,3⟩
def second : Call := ⟨some (.visible 0),1,4⟩
def actors : Handler := fun a d pre => match a,d.message,pre with
  | .hidden 0,0,0 => some ⟨1,[(.visible 0,1)]⟩
  | .visible 0,1,0 => some ⟨1,[(.hidden 1,2),(.hidden 1,4)]⟩
  | .hidden 1,2,0 => some ⟨1,[(.visible 0,3)]⟩
  | .visible 0,3,1 => some ⟨2,[]⟩
  | .hidden 1,4,1 => some ⟨2,[]⟩
  | _,_,_ => none

def right := [Token.toPublic outer,.toPrivate first,.toPublic inner,.endPublic,
  .endPrivate,.toPrivate second,.endPrivate,.endPublic]
def misplaced := [Token.toPublic outer,.toPrivate first,.toPublic inner,.toPrivate second,
  .endPrivate,.endPublic,.endPrivate,.endPublic]

def summary (s : Side) := (s.inputs,s.state 0,s.state 1)
def privateView (gs : Groups) := (privateFuel 30 actors 0 0 blank gs).map
  (Except.map fun (w,s) => (w,summary s))
def publicView (w : List Token) := (publicFuel 40 actors blank w).map (Except.map summary)

def privateLog : List (Call × Nat) := [(⟨none,0,0⟩,0),(first,0),(second,1)]
theorem nested_words_and_first_error :
    privateView [[first,second],[]] = some (.ok (right,privateLog,1,2)) ∧
    publicView right = some (.ok ([(outer,0),(inner,1)],2,0)) ∧
    privateView [[first],[second]] = some (.ok (misplaced,privateLog,1,2)) ∧
    publicView misplaced = some (.error (.boundaryMismatch 3)) := ⟨rfl,rfl,rfl,rfl⟩

/-- In a malformed row the last entry is checked before any callback is run.
In a well-placed but reversed row the first dispatched guest instead fails on
its staged pre-state. Missing and trailing rows have distinct outcomes. -/
theorem eager_row_and_order :
    privateView [[second,{first with sender := some (.hidden 7)}]] =
      some (.error (.undeclaredSender (some (.hidden 7)))) ∧
    privateView [[second,first],[]] = some (.error (.handler (.hidden 1))) ∧
    privateView [] = some (.error (.missingPredictions 0)) ∧
    privateView [[first,second],[],[]] = some (.error .unusedPredictions) := ⟨rfl,rfl,rfl,rfl⟩

theorem raw_cursor_diagnostics :
    publicView [] = some (.ok ([],0,0)) ∧ publicView [.endPrivate] = some (.error .incompleteBoundary) ∧
    publicView [.toPublic outer,.toPrivate first] = some (.error (.boundaryMismatch 2)) ∧
    publicView [.toPublic outer,.toPrivate second] = some (.error (.crossMessageMismatch 1)) :=
  ⟨rfl,rfl,rfl,rfl⟩


private def wholeView (observe : Bool) (n : Nat) :=
  (fuel (wholeStep observe actors) n (wholeStart observe 0 0 blank blank)).map
    (Except.map fun out => (out.book,out.word,summary out.privateSide,summary out.publicSide))

/-- The actual preview uses five deliveries, two public-close pops and
finish. Only the observed execution needs the two additional private closes. -/
theorem whole_nested_book_and_physical_pops :
    wholeView false 7 = none ∧
    wholeView false 8 = some (.ok (⟨[[first,second],[]],[],[]⟩,[],(privateLog,1,2),([(outer,0),(inner,1)],2,0))) ∧
    wholeView true 9 = none ∧
    wholeView true 10 = some (.ok (⟨[[first,second],[]],[],[]⟩,right,(privateLog,1,2),([(outer,0),(inner,1)],2,0))) :=
  ⟨rfl,rfl,rfl,rfl⟩

end LEE.V041.Tagged.Checks
