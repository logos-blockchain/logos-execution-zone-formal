import ComponentWireAttempt
import ComponentWireOrigin

/-! The diagnostic observer accepts precisely the completed public plays of
the original saturated endpoint. Both use only the public cells and an offered
word. The public root is idle at the start and must have no suspended frames
at successful completion. -/
set_option autoImplicit false
namespace LEE.Component.WireAttempt
variable {A M O E : Type} {S : A → Type} {side : A → Bool}
private abbrev State (side : A → Bool) (M : Type) (S : A → Type) := SideState side true M S
private abbrev Log (A M O : Type) := List (Delivery A M × O)
variable [DecidableEq A] [DecidableEq M] {h : SideHandlers side true M O E S}

private def Rest (h : SideHandlers side true M O E S) (s : State side M S) (w : Word A M)
    (prev total : Log A M O) (final : State side M S) : Prop :=
  ∃ chunks, Plays true (saturate side true h) none s w chunks final ∧ prev ++ chunks.flatten = total

private def After (h : SideHandlers side true M O E S) (p : Option (Port (Delivery A M)))
    (s : State side M S) (w : Word A M) (prev total : Log A M O) (final : State side M S) : Prop :=
  match p with
  | none => w = [] ∧ s = final ∧ prev = total
  | some port => ∃ rem, w = (true,port) :: rem ∧ Rest h s rem prev total final

private def Firing (h : SideHandlers side true M O E S) (s : State side M S) (w : Word A M)
    (prev total : Log A M O) (final : State side M S) : Prop :=
  ∃ burst v, LocalRun (localTick side true h) s (.ok (burst,v)) ∧
    After h burst.next v w (prev ++ burst.events) total final

private def View (h : SideHandlers side true M O E S) (q : Cursor side M O S)
    (total : Log A M O) (final : State side M S) := match q.phase with
  | .waiting => Rest h q.machine q.remaining q.events total final
  | .active => Firing h q.machine q.remaining q.events total final

omit [DecidableEq A] [DecidableEq M] in
private theorem received_iff {q v : Cursor side M O S} {p rem} :
    receive (E := E) side q p rem = .inr v ↔
      ∃ s, acceptInput (E := E) side true q.machine (.incoming p) = .ok s ∧
        v = ⟨.active,s,rem,q.offset+1,q.events⟩ := by
  unfold receive
  split
  · rename_i s good
    simp [good,eq_comm]
  · rename_i err bad
    simp [bad]

omit [DecidableEq A] [DecidableEq M] in
private theorem wait_next {q v : Cursor side M O S} (eq : wait (E := E) side q = .inr v) :
    ∃ p rem s, q.remaining = (false,p) :: rem ∧
      acceptInput (E := E) side true q.machine (.incoming p) = .ok s ∧
      v = ⟨.active,s,rem,q.offset+1,q.events⟩ := by
  unfold wait at eq
  split at eq
  · rename_i hd
    obtain ⟨s,en,rfl⟩ := received_iff.mp eq
    exact ⟨_,_,s,hd,en,rfl⟩
  · split at eq
    · split at eq <;> contradiction
    · split at eq
      · rename_i hd
        obtain ⟨s,en,rfl⟩ := received_iff.mp eq
        exact ⟨_,_,s,hd,en,rfl⟩
      · contradiction

omit [DecidableEq A] [DecidableEq M] in
private theorem wait_ok {q : Cursor side M O S} {result}
    (eq : wait (E := E) side q = .inl (.ok result)) :
    q.remaining = [] ∧ q.machine.stack = [] ∧ (q.events,q.machine.cells) = result := by
  unfold wait at eq
  split at eq
  · unfold receive at eq; split at eq <;> cases eq
  · split at eq
    · rename_i empty
      split at eq
      · rename_i eos
        exact ⟨List.isEmpty_iff.mp eos,List.isEmpty_iff.mp empty,by simpa using eq⟩
      · cases eq
    · split at eq
      · unfold receive at eq; split at eq <;> cases eq
      · cases eq

private theorem emitted {q v : Cursor side M O S} {p s}
    (eq : emission (E := E) side q p s = .inr v) :
    ∃ rem, q.remaining = (true,p) :: rem ∧ v = ⟨.waiting,s,rem,q.offset+1,q.events⟩ := by
  unfold emission at eq
  dsimp only at eq
  split at eq
  · cases eq; exact ⟨_,by assumption,rfl⟩
  · split at eq
    · rename_i matched
      have same := of_decide_eq_true (Bool.and_eq_true_iff.mp matched).2
      cases same; cases eq
      exact ⟨_,by assumption,rfl⟩
    · contradiction
  · contradiction

omit [DecidableEq M] in
private theorem before_input {s active : State side M S} {p w prev total final}
    (admit : acceptInput (E := E) side true s (.incoming p) = .ok active)
    (later : Firing h active w prev total final) : Rest h s ((false,p) :: w) prev total final := by
  obtain ⟨⟨ev,port⟩,u,localRun,after⟩ := later
  have burst : .ok (⟨ev,port⟩,u) ∈ saturate side true h s (.incoming p) := by
    rw [mem_saturate_iff,admit]; exact localRun
  cases port with
  | none =>
    obtain ⟨rfl,rfl,eq⟩ := after
    exact ⟨[ev],.receive (.finish burst),by simpa using eq⟩
  | some port =>
    obtain ⟨rem,rfl,chunks,tail,eq⟩ := after
    exact ⟨ev :: chunks,.receive (.send burst tail),by simpa [List.append_assoc] using eq⟩

omit [DecidableEq M] in
private theorem done_stack {s u : State side M S} (t : localTick side true h s = .done u) :
    u.stack = [] := by
  obtain ⟨stack,cells⟩ := s
  cases stack with
  | nil => cases t; rfl
  | cons task rest =>
    cases task with
    | sendReturn | awaitReturn => contradiction
    | issue d =>
      by_cases home : side d.target = true
      · rw [localTick_issue_home _ _ _ _ _ _ home] at t
        split at t <;> contradiction
      · rw [localTick_issue_foreign _ _ _ _ _ _ home] at t; contradiction

private theorem of_success {q : Cursor side M O S} {out}
    (r : Run side h q out) {total cells} (ok : out = .ok (total,cells)) :
    View h q total ⟨[],cells⟩ := by
  induction r with
  | @stop q out last =>
    rw [ok] at last
    obtain ⟨ph,s,w,n,prev⟩ := q
    cases ph with
    | waiting =>
      obtain ⟨eos,stack,logs⟩ := wait_ok last
      cases s; cases logs; cases stack; cases eos
      exact ⟨[],.idle,by simp⟩
    | active =>
      simp only [step] at last
      split at last
      · cases last
      · unfold emission at last
        dsimp only at last; split at last <;> try cases last
        split at last <;> cases last
      · rename_i u done
        split at last
        · rename_i eos
          obtain ⟨us,uc⟩ := u
          have emp := done_stack done
          cases last; cases emp
          exact ⟨_,_,.done done,List.isEmpty_iff.mp eos,rfl,by simp⟩
        · cases last
      · cases last
  | @next q v out more _ ih =>
    obtain ⟨ph,s,w,n,prev⟩ := q
    cases ph with
    | waiting =>
      obtain ⟨p,rem,act,word,admit,rfl⟩ := wait_next more
      cases word
      exact before_input admit (ih ok)
    | active =>
      simp only [step] at more
      split at more
      · rename_i e u fired
        cases more
        obtain ⟨⟨ys,p⟩,v,steps,after⟩ := ih ok
        exact ⟨⟨e.toList ++ ys,p⟩,v,.next fired steps,by simpa [List.append_assoc] using after⟩
      · rename_i p u emit
        obtain ⟨rem,hd,rfl⟩ := emitted more
        exact ⟨_,_,.yield emit,rem,hd,by simpa using ih ok⟩
      · split at more <;> contradiction
      · contradiction


private theorem enter_step {s v : State side M S} {p w n xs}
    (admit : acceptInput (E := E) side true s (.incoming p) = .ok v) :
    step side h ⟨.waiting,s,(false,p) :: w,n,xs⟩ = .inr ⟨.active,v,w,n+1,xs⟩ := by
  cases p with
  | call d => exact received_iff.mpr ⟨_,admit,rfl⟩
  | returned =>
    obtain ⟨stack,cells⟩ := s
    cases stack with
    | nil => cases admit
    | cons task rest => exact received_iff.mpr ⟨_,admit,rfl⟩

private abbrev Named (p : Port (Delivery A M)) := ∀ d, p = .call d → d.sender.isSome = true

private def Continue (h : SideHandlers side true M O E S) (p : Option (Port (Delivery A M)))
    (s : State side M S) (w : Word A M) (n : Nat) (prev : Log A M O) (out : Result side M O E S) :=
  match p with
  | none => w = [] ∧ out = Except.ok (prev,s.cells)
  | some port => ∃ rem, w = (true,port) :: rem ∧ Named port ∧ Run side h ⟨.waiting,s,rem,n+1,prev⟩ out

private theorem before_burst {s : State side M S} {result}
    (localRun : LocalRun (localTick side true h) s result) {burst u} (ok : result = .ok (burst,u))
    (w : Word A M) (n : Nat) (prev : Log A M O) {out}
    (after : Continue h burst.next u w n (prev ++ burst.events) out) :
    Run side h ⟨.active,s,w,n,prev⟩ out := by
  induction localRun generalizing burst u prev with
  | done fired =>
    cases ok
    obtain ⟨rfl,rfl⟩ := after
    exact .stop (by simp [step,fired])
  | @yield s port t fired =>
    cases ok
    obtain ⟨w,rfl,named,tail⟩ := after
    apply Run.next (q' := ⟨.waiting,t,w,n+1,prev⟩)
    · cases port with
      | returned => simp [step,fired,emission]
      | call d => simp [step,fired,emission,named d rfl]
    · simpa using tail
  | fail _ => cases ok
  | @next s x t result fired _ ih =>
    cases result with
    | error => cases ok
    | ok pair =>
      obtain ⟨⟨ys,p⟩,v⟩ := pair
      cases ok
      apply Run.next (q' := ⟨.active,t,w,n,prev ++ x.toList⟩) (by simp [step,fired])
      exact ih rfl _ (by simpa only [List.append_assoc] using after)

omit [DecidableEq M] in
private theorem from_saturation {s : State side M S} {i burst u}
    (mem : .ok (burst,u) ∈ saturate side true h s i) :
    ∃ active, acceptInput (E := E) side true s i = .ok active ∧
      LocalRun (localTick side true h) active (.ok (burst,u)) := by
  rw [mem_saturate_iff] at mem
  cases en : acceptInput (E := E) side true s i with
  | error e => rw [en] at mem; contradiction
  | ok v => rw [en] at mem; exact ⟨_,rfl,mem⟩

private def Before (h : SideHandlers side true M O E S)
    (i : Option (Input (Request A M) (Port (Delivery A M)))) (s : State side M S)
    (w : Word A M) (n : Nat) (prev : Log A M O) (out : Result side M O E S) := match i with
  | none => Run side h ⟨.waiting,s,w,n,prev⟩ out
  | some (.incoming p) => Run side h ⟨.waiting,s,(false,p)::w,n,prev⟩ out
  | some (.start _) => True

private theorem of_plays {i s w chunks final}
    (play : Plays true (saturate side true h) i s w chunks final) (empty : final.stack = [])
    (named : ∀ d, (true,Port.call d) ∈ w → d.sender.isSome = true) (n : Nat) (prev : Log A M O) :
    Before h i s w n prev (.ok (prev ++ chunks.flatten,final.cells)) := by
  induction play generalizing n prev with
  | idle =>
    apply Run.stop
    simp [step,wait,empty]
  | receive _ ih =>
    apply ih empty
    intro d mem
    exact named d (.tail _ mem)
  | @finish s i ev u run =>
    cases i with
    | start => trivial
    | incoming p =>
      obtain ⟨active,en,steps⟩ := from_saturation run
      apply Run.next (enter_step en)
      apply before_burst steps rfl
      exact ⟨rfl,by simp⟩
  | @send s i port ev u rest xs final run _ ih =>
    cases i with
    | start => trivial
    | incoming p =>
      obtain ⟨active,en,steps⟩ := from_saturation run
      apply Run.next (enter_step en)
      apply before_burst steps rfl
      refine ⟨rest,rfl,?_,?_⟩
      · rintro d rfl
        exact named d (.head _)
      · have names d (mem : (true,Port.call d) ∈ rest) := named d (.tail _ mem)
        simpa [List.append_assoc,Before] using ih empty names (n+2) (prev ++ ev)

/-- On every offered word the new diagnostic run's successes are exactly the
completed independent public plays of the original component. Each successful
burst contributes all its ordered activations, and every public final cell is
preserved. A truncated word with a suspended callback is excluded by the final
empty stack in this statement. No sender validity hypothesis is required. -/
theorem success_iff_plays (side : A → Bool) (h : SideHandlers side true M O E S)
    (cells final : SideCells side true S) (word : Word A M) (observed : List (Delivery A M × O)) :
    .ok (observed,final) ∈ run side h cells word ↔
      ∃ chunks, Plays true (saturate side true h) none ⟨[],cells⟩ word chunks ⟨[],final⟩ ∧
        chunks.flatten = observed := by
  rw [mem_run_iff]
  constructor
  · intro finished
    obtain ⟨chunks,play,events⟩ := of_success finished rfl
    exact ⟨chunks,play,by simpa using events⟩
  · rintro ⟨chunks,play,rfl⟩
    have names d (mem : (true,Port.call d) ∈ word) : d.sender.isSome = true := by
      obtain ⟨a,sender,_⟩ := WireOrigin.outgoing play d mem
      simp [sender]
    simpa [Before,start] using of_plays play rfl names 0 []

end LEE.Component.WireAttempt
