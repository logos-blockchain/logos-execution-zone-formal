import FlatSplitPrivate
import TaggedPrivateFrames

/-! Expose the individual local ticks inside the earlier private preparation
relation. This comparison module imports the endpoint interface; the tagged
machine and its stack decomposition have no dependency on it. -/
set_option autoImplicit false
namespace LEE.V041.Tagged.PrivateTurns
open WorkStack FlatRefinement FlatSplit
open Component (Tick LocalRun prefixBurst)

inductive Go (h : Handler) : Bool → PrivateState → Cursor → List Token → List Event → PrivateState → Prop where
  | done {s u} : guestTick h false s = .done u → Go h true s ⟨[],[]⟩ [] [] u
  | next {s mid q w es u x} : guestTick h false s = .next x mid → Go h true mid q w es u →
      Go h true s q w (x.toList ++ es) u
  | outward {s mid w es u d row gs saved} : guestTick h false s = .yield (.call (toDelivery (.pub d))) mid →
      Go h false mid ⟨gs,row::saved⟩ w es u →
      Go h true s ⟨row::gs,saved⟩ (.toPublic d::w) es u
  | closePrivate {s mid q w es u} : guestTick h false s = .yield .returned mid →
      Go h false mid q w es u → Go h true s q (.endPrivate::w) es u
  | idle {s} : Go h false s ⟨[],[]⟩ [] [] s
  | callback {s mid gs d row saved w es u} : FromPublic d →
      Enter false s (.incoming (.call (toDelivery (.priv d)))) mid →
      Go h true mid ⟨gs,row::saved⟩ w es u →
      Go h false s ⟨gs,(d::row)::saved⟩ (.toPrivate d::w) es u
  | closePublic {s mid gs saved w es u} : Enter false s (.incoming .returned) mid →
      Go h true mid ⟨gs,saved⟩ w es u →
      Go h false s ⟨gs,[]::saved⟩ (.endPublic::w) es u

private inductive End (h : Handler) : Option BoundaryPort → PrivateState → Cursor →
    List Token → List Event → PrivateState → Prop where
  | done {s} : End h none s ⟨[],[]⟩ [] [] s
  | outward {s d row gs saved w es u} : Go h false s ⟨gs,row::saved⟩ w es u →
      End h (some (.call (toDelivery (.pub d)))) s ⟨row::gs,saved⟩ (.toPublic d::w) es u
  | returned {s q w es u} : Go h false s q w es u →
      End h (some .returned) s q (.endPrivate::w) es u

private theorem expand {h s ans} (run : LocalRun (guestTick h false) s ans) :
    ∀ {xs p mid q w es u}, ans = .ok (⟨xs,p⟩,mid) → End h p mid q w es u →
      Go h true s q w (xs ++ es) u := by
  induction run with
  | fail => intro _ _ _ _ _ _ _ eq; cases eq
  | done tick => intro xs p mid q w es u eq k; cases eq; cases k; exact .done tick
  | yield tick =>
    intro xs p mid q w es u eq k
    cases eq
    cases k with
    | outward tail => exact .outward tick tail
    | returned tail => exact .closePrivate tick tail
  | @next s x mid ans tick _ ih =>
    intro xs p last q w es u eq k
    cases ans with
    | error => cases eq
    | ok pair =>
      obtain ⟨⟨ys,port⟩,last⟩ := pair
      cases eq
      simpa [List.append_assoc] using Go.next tick (ih rfl k)

def Start (h : Handler) (i : Option LocalInput) (s : PrivateState) (q : Cursor)
    (w : List Token) (es : List Event) (u : PrivateState) : Prop :=
  match i with
  | none => Go h false s q w es u
  | some input => ∃ active, Enter false s input active ∧ Go h true active q w es u

theorem prepare_start {h i s q w chunks u} (run : Prepare h i s q w chunks u) :
    Start h i s q w chunks.flatten u := by
  induction run with
  | idle => exact .idle
  | finish step =>
    obtain ⟨a,ha,run⟩ := step
    exact ⟨_,ha,by simpa using expand run rfl End.done⟩
  | outward step _ ih =>
    obtain ⟨a,ha,run⟩ := step
    exact ⟨_,ha,by simpa using expand run rfl (End.outward ih)⟩
  | closePrivate step _ ih =>
    obtain ⟨a,ha,run⟩ := step
    exact ⟨_,ha,by simpa using expand run rfl (End.returned ih)⟩
  | callback pub _ ih =>
    obtain ⟨a,ha,next⟩ := ih
    exact .callback pub ha next
  | closePublic _ ih =>
    obtain ⟨a,ha,next⟩ := ih
    exact .closePublic ha next

private inductive Busy (h : Handler) : PrivateState → Cursor → List Token → List (List Event) → PrivateState → Prop where
  | finish {s ev u} : LocalRun (guestTick h false) s (.ok (⟨ev,none⟩,u)) →
      Busy h s ⟨[],[]⟩ [] [ev] u
  | outward {s ev d n row gs saved w chunks u} :
      LocalRun (guestTick h false) s (.ok (⟨ev,some (.call (toDelivery (.pub d)))⟩,n)) →
      Prepare h none n ⟨gs,row::saved⟩ w chunks u →
      Busy h s ⟨row::gs,saved⟩ (.toPublic d::w) (ev::chunks) u
  | returned {s ev n q w chunks u} : LocalRun (guestTick h false) s (.ok (⟨ev,some .returned⟩,n)) →
      Prepare h none n q w chunks u → Busy h s q (.endPrivate::w) (ev::chunks) u

private theorem Busy.enter {h s active q w chunks u i} (b : Busy h active q w chunks u)
    (input : Enter false s i active) : Prepare h (some i) s q w chunks u := by
  cases b with
  | finish run => exact .finish ⟨_,input,run⟩
  | outward run p => exact .outward ⟨_,input,run⟩ p
  | returned run p => exact .closePrivate ⟨_,input,run⟩ p

private theorem Busy.next {h s mid q w chunks u x} (b : Busy h mid q w chunks u)
    (step : guestTick h false s = .next x mid) :
    ∃ chunks', chunks'.flatten = x.toList ++ chunks.flatten ∧ Busy h s q w chunks' u := by
  cases b with
  | finish run => exact ⟨_,by simp,.finish (.next step run)⟩
  | outward run p => exact ⟨_,by simp,.outward (.next step run) p⟩
  | returned run p => exact ⟨_,by simp,.returned (.next step run) p⟩

private theorem Go.repack {h active s q w es u} (run : Go h active s q w es u) :
    ∃ chunks, chunks.flatten = es ∧ (if active then Busy h s q w chunks u else Prepare h none s q w chunks u) := by
  induction run with
  | done tick => exact ⟨[[]],rfl,Busy.finish (.done tick)⟩
  | next tick _ ih =>
    obtain ⟨chunks,rfl,b⟩ := ih
    exact Busy.next b tick
  | outward tick _ ih =>
    obtain ⟨chunks,rfl,p⟩ := ih
    exact ⟨[]::chunks,rfl,Busy.outward (.yield tick) p⟩
  | closePrivate tick _ ih =>
    obtain ⟨chunks,rfl,p⟩ := ih
    exact ⟨[]::chunks,rfl,Busy.returned (.yield tick) p⟩
  | idle => exact ⟨[],rfl,Prepare.idle⟩
  | callback pub ha _ ih =>
    obtain ⟨chunks,rfl,b⟩ := ih
    exact ⟨_,rfl,Prepare.callback pub (Busy.enter b ha)⟩
  | closePublic ha _ ih =>
    obtain ⟨chunks,rfl,b⟩ := ih
    exact ⟨_,rfl,Prepare.closePublic (Busy.enter b ha)⟩

theorem start_iff {h i s q w es u} : Start h i s q w es u ↔
    ∃ chunks, chunks.flatten = es ∧ Prepare h i s q w chunks u := by
  constructor
  · cases i with
    | none =>
      intro run
      simpa using (Go.repack run)
    | some i =>
      rintro ⟨_,ha,run⟩
      obtain ⟨chunks,rfl,b⟩ := run.repack
      exact ⟨_,rfl,Busy.enter b ha⟩
  · rintro ⟨_,rfl,run⟩; exact prepare_start run

end LEE.V041.Tagged.PrivateTurns
