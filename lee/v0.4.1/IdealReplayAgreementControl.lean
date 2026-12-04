import TaggedPublicIndex

/-! Group the public scanner's administrative pops into a wait or active
state. Each control step preserves every first rejection and consumes one
or two physical pops. This comparison control is outside the release model. -/
set_option autoImplicit false
namespace LEE.V041.IdealReplay
open WorkStack Tagged Tagged.PublicControl

structure Control where
  phase : Phase
  staged : Side
  offset : Nat

abbrev Answer := Except Tagged.Error Side

def controlStep (h : Handler) (word : List Token) (q : Control) : Answer ⊕ Control :=
  let i := q.offset
  let s := q.staged
  match q.phase with
  | .wait k =>
    match word[i]? with
    | some (.toPublic d) =>
      if d.sender.isSome then .inr ⟨.active (.job (.pub d) (.close k)),s,i+1⟩
      else .inl (.error .missingSender)
    | other => match k with
      | .root => .inl (if i = word.length then .ok s else .error .incompleteBoundary)
      | .callback a =>
        if other == some .endPrivate then .inr ⟨.active a,s,i+1⟩
        else .inl (.error (.boundaryMismatch i))
  | .active (.close k) =>
    if word[i]? == some .endPublic then .inr ⟨.wait k,s,i+1⟩
    else .inl (.error (.boundaryMismatch i))
  | .active (.job (.priv d) a) =>
    match word[i]? with
    | some (.toPrivate predicted) =>
      if d.sender.isSome && d == predicted then .inr ⟨.wait (.callback a),s,i+1⟩
      else .inl (.error (.crossMessageMismatch i))
    | _ => .inl (.error (.boundaryMismatch i))
  | .active (.job (.pub d) a) =>
    match dispatch h .visible d s with
    | none => .inl (.error (.handler (.visible d.receiver)))
    | some (u,sent) => .inr ⟨.active (sent.foldr Active.job a),u,i⟩

def controlStart (s : Side) : Control := ⟨.wait .root,s,0⟩
def controlRun (h : Handler) (s : Side) (w : List Token) := eval (controlStep h w) (controlStart s)

end LEE.V041.IdealReplay
