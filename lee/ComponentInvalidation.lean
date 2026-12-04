import ComponentInteraction

/-! Work backwards through an offered wire to characterize the live states that
can realize it. A port demand concerns the actual response of this partial
component. The postcondition may observe the new local log and final state. -/
set_option autoImplicit false
namespace LEE.Component.Invalidation

variable {R W O E T : Type}

def requirements (b : Bool) (p : Open (Input R W) (Burst W O) E T)
    (post : List O → T → Prop) :
    List (Bool × W) → Option (Input R W) → T → Prop
  | [], none, s => post [] s
  | [], some i, s => ∃ ev u, .ok (⟨ev,none⟩,u) ∈ p s i ∧ post ev u
  | (origin,w)::rest, none, s =>
    origin = !b ∧ requirements b p post rest (some (.incoming w)) s
  | (origin,w)::rest, some i, s =>
    origin = b ∧ ∃ ev next, .ok (⟨ev,some w⟩,next) ∈ p s i ∧
      requirements b p (fun later u => post (ev ++ later) u) rest none next

theorem requirements_iff (b : Bool) (p : Open (Input R W) (Burst W O) E T)
    (post : List O → T → Prop) (w i s) :
    requirements b p post w i s ↔ ∃ chunks u, Plays b p i s w chunks u ∧ post chunks.flatten u := by
  induction w generalizing post i s with
  | nil =>
    cases i with
    | none =>
      constructor
      · intro ok; exact ⟨[],s,.idle,ok⟩
      · rintro ⟨_,_,play,ok⟩; cases play; exact ok
    | some i =>
      constructor
      · rintro ⟨ev,u,burst,ok⟩; exact ⟨[ev],u,.finish burst,by simpa using ok⟩
      · rintro ⟨_,_,play,ok⟩; cases play with
        | finish burst => exact ⟨_,_,burst,by simpa using ok⟩
  | cons token rest ih =>
    obtain ⟨origin,w⟩ := token
    cases i with
    | none =>
      constructor
      · rintro ⟨rfl,tail⟩
        obtain ⟨chunks,u,play,ok⟩ := (ih ..).mp tail
        exact ⟨chunks,u,.receive play,ok⟩
      · rintro ⟨_,_,play,ok⟩; cases play with
        | receive tail => exact ⟨rfl,(ih ..).mpr ⟨_,_,tail,ok⟩⟩
    | some i =>
      constructor
      · rintro ⟨rfl,ev,next,burst,tail⟩
        obtain ⟨chunks,u,play,ok⟩ := (ih ..).mp tail
        exact ⟨ev::chunks,u,.send burst play,ok⟩
      · rintro ⟨_,_,play,ok⟩; cases play with
        | send burst tail => exact ⟨rfl,_,_,burst,(ih ..).mpr ⟨_,_,tail,ok⟩⟩

end LEE.Component.Invalidation
