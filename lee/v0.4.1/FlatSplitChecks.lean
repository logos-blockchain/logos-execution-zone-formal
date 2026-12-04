import FlatSplitPrivate
import FlatSplitReplay

/-! Independent private and public executions for the two-callback regression
from the tagged correspondence tests (`release_cases.rs`). -/
set_option autoImplicit false
namespace LEE.V041.FlatSplit.Checks
open WorkStack (Actor Call Side Token Handler)
open FlatRefinement (side toDelivery request ports localState program)

private def initial : Side := ⟨fun _ => 0, []⟩
private def root : Call := ⟨none, 0, 0⟩
private def outer : Call := ⟨some (.hidden 0), 0, 1⟩
private def first : Call := ⟨some (.visible 0), 1, 2⟩
private def inner : Call := ⟨some (.hidden 1), 0, 3⟩
private def second : Call := ⟨some (.visible 0), 1, 4⟩

private def actors : Handler := fun a d pre =>
  match a, d.message, pre with
  | .hidden 0, 0, 0 => some ⟨1, [(.visible 0, 1)]⟩
  | .visible 0, 1, 0 => some ⟨1, [(.hidden 1, 2), (.hidden 1, 4)]⟩
  | .hidden 1, 2, 0 => some ⟨1, [(.visible 0, 3)]⟩
  | .visible 0, 3, 1 => some ⟨2, []⟩
  | .hidden 1, 4, 1 => some ⟨2, []⟩
  | _, _, _ => none

private def write (cells : Nat → Nat) (id value : Nat) :=
  fun n => if n = id then value else cells n

private def privateFinal : Side := ⟨write (write (write initial.state 0 1) 1 1) 1 2,
  [(root,0),(first,0),(second,1)]⟩
private def publicFinal : Side := ⟨write (write initial.state 0 1) 0 2, [(outer,0),(inner,1)]⟩

private def rightWord : List Token :=
  [.toPublic outer, .toPrivate first, .toPublic inner, .endPublic,
   .endPrivate, .toPrivate second, .endPrivate, .endPublic]

private def wrongWord : List Token :=
  [.toPublic outer, .toPrivate first, .toPublic inner, .toPrivate second,
   .endPrivate, .endPublic, .endPrivate, .endPublic]

private theorem invoke_yield {X W E Q : Type} {tick : Q → Component.Tick X W E Q}
    {s a u e p} (guest : tick s = .next (some e) a) (cross : tick a = .yield p u) :
    Component.LocalRun tick s (.ok (⟨[e],some p⟩,u)) :=
  .next guest (.yield cross)

local macro "guest" : term => `(by
  apply guestBurst_loop_iff.mpr
  first | exact invoke_yield rfl rfl | exact Component.LocalRun.yield rfl |
          exact Component.LocalRun.done rfl)

/-- The second predicted callback sees the first callback's staged write on
either private execution. Moving it into the inner row changes the fourth token. -/
theorem private_accepts_both :
    PrivatePart actors 0 0 initial [[first,second],[]] rightWord privateFinal ∧
    PrivatePart actors 0 0 initial [[first],[second]] wrongWord privateFinal := by
  constructor
  · exact ⟨_, .outward guest (.callback ⟨_,rfl⟩ (.outward guest
      (.closePublic (.closePrivate guest (.callback ⟨_,rfl⟩
        (.closePrivate guest (.closePublic (.finish guest)))))))), rfl⟩
  · exact ⟨_, .outward guest (.callback ⟨_,rfl⟩ (.outward guest
      (.callback ⟨_,rfl⟩ (.closePrivate guest (.closePublic
        (.closePrivate guest (.closePublic (.finish guest)))))))), rfl⟩

local macro "publicBurst" : term => `(guestBurst_iff.mp guest)

private theorem public_play : ∃ chunks, Component.Plays true
    (Component.sessionEndpoints side (program actors) true) none (localState true initial)
    (ports rightWord) chunks (localState true publicFinal) ∧
    publicFinal.inputs = initial.inputs ++ chunks.flatten.map FlatRefinement.logEntry := by
  exact ⟨_, .receive (.send publicBurst (.receive (.send publicBurst
    (.receive (.send publicBurst (.receive (.send publicBurst .idle))))))), rfl⟩

theorem public_accepts_correct : Replay actors initial rightWord publicFinal :=
  replay_of_sideAccepts public_play

private theorem same_first_burst {b : Bool} {R W O E T : Type}
    {p : Component.Open (Component.Input R W) (Component.Burst W O) E T}
    {s f g i a c xs ys mine theirs} (left : Component.Plays b p (some i) s ((b,a)::xs) mine f)
    (right : Component.Plays b p (some i) s ((b,c)::ys) theirs g) :
    a = c ∧ ∃ n m k, Component.Plays b p none n xs m f ∧ Component.Plays b p none n ys k g := by
  cases left with
  | send a la =>
    cases right with
    | send b lb =>
      cases Part.mem_unique a b
      exact ⟨rfl,_,_,_,la,lb⟩

/-- Rejection is already forced at the fourth token, independent of the
proposed public log and final cells. The live nested callee returned immediately. -/
theorem public_rejects_displaced (final : Side) : ¬ Replay actors initial wrongWord final := by
  intro accepted
  have origins : FlatRefinement.PublicOrigins wrongWord := by
    intro d member
    simp [wrongWord] at member
    rcases member with rfl | rfl <;> exact ⟨_,rfl⟩
  obtain ⟨_,bad,_⟩ := (replay_iff_play origins).mp accepted
  obtain ⟨_,good,_⟩ := public_play
  cases bad with
  | receive bad =>
    cases good with
    | receive good =>
      obtain ⟨_,_,_,_,firstGood,firstBad⟩ := same_first_burst good bad
      cases firstGood with
      | receive innerGood =>
        cases firstBad with
        | receive innerBad =>
          have wrong := (same_first_burst innerGood innerBad).1
          contradiction

end LEE.V041.FlatSplit.Checks
