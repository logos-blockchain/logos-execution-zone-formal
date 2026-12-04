import ComponentWireScript

/-! Projecting the completed script interaction preserves failures by their
source, successful public activations and cells, and divergence. -/
set_option autoImplicit false
namespace LEE.Component.Machine
variable {W O E Q F R : Type}

def observedStep (tick : Q → Move W O E Q F) (bad : E → R) (done : List O → F → R)
    (q : Q × List O) : R ⊕ (Q × List O) :=
  match tick q.1 with
  | .fail e => .inl (bad e)
  | .done f => .inl (done q.2 f)
  | .more pre v => .inr (v,q.2 ++ pre.events)

def observeResult (bad : E → R) (done : List O → F → R) : Result W O E F → R
  | .error e => bad e | .ok (tr,f) => done tr.events f

open private advance from ComponentMachine
/-- Observe finite execution with a result function that needs the event log
and final state. The discarded wire never enters the observer or affects the
domain of the original evaluation. -/
theorem map_eval (tick : Q → Move W O E Q F) (bad : E → R) (done : List O → F → R) (q : Q) :
    Part.map (observeResult bad done) (eval tick q) =
      PFun.fix (fun s => Part.some (observedStep tick bad done s)) (q,[]) := by
  apply Eq.symm
  apply fix_commutes (advance tick) _ (fun s => (s.1,s.2.events)) (observeResult bad done) _ (q,⟨[],[]⟩)
  intro s
  cases e : tick s.1 <;> simp [advance,observedStep,e,observeResult,Sum.map]
end LEE.Component.Machine

namespace LEE.Component.WireScript
open WireAttempt (Word Cursor)
variable {A M O E : Type} {S : A → Type}
private abbrev Answer (side : A → Bool) (M O E : Type) (S : A → Type) :=
  Except (Cause E) (List (X A M O) × SideCells side true S)

private def done (side : A → Bool) (events : List (X A M O)) (s : PairState (State side M S)) :
    Answer side M O E S :=
  if (s false).isEmpty && (s true).stack.isEmpty then .ok (events,(s true).cells) else .error .wire

private def fused (side : A → Bool) (q : Cursor side M O S) : Ready (State side M S) × List (X A M O) :=
  (⟨match q.phase with | .waiting => false | .active => true, pair side q.remaining q.machine⟩,q.events)

private theorem stopped {side : A → Bool} [DecidableEq A] (h : SideHandlers side true M O E S)
    (s : SideState side true M S) :
    match localTick side true h s with
    | .done u => u.stack = []
    | .fail (.handler _) => ∃ d rest, s.stack = .issue d :: rest
    | _ => True := by
  obtain ⟨stack,cells⟩ := s
  cases stack with
  | nil => rfl
  | cons t rest =>
    cases t with
    | awaitReturn | sendReturn => trivial
    | issue d =>
      by_cases home : side d.target = true
      · rw [localTick_issue_home side true h cells d rest home]
        cases fired : h ⟨d.target,home⟩ (cells ⟨d.target,home⟩) d with
        | error => exact ⟨_,_,rfl⟩
        | ok r => obtain ⟨_,_⟩ := r; trivial
      · rw [localTick_issue_foreign side true h cells d rest home]; trivial

private theorem valid_incoming (side : A → Bool) (d : Delivery A M) :
    (side d.target == true && d.sender.any (fun a => side a != true)) = authentic side d := by
  simp [authentic]

@[local simp] private theorem pub (side : A → Bool) (w : Word A M) (s : SideState side true M S) :
    pair side w s true = s := rfl

@[local simp] private theorem priv (side : A → Bool) (w : Word A M) (s : SideState side true M S) :
    pair side w s false = w := rfl

private theorem step_false {T : Bool → Type} {R W Y F : Type} (tick : Ready.Ticks T W Y F)
    (receive : Ready.Admit T R W F) (s : PairState T) :
    Ready.step tick receive ⟨false,s⟩ = (match tick false (s false) with
      | .fail e => .fail e
      | .done u => .done (putSide s false u)
      | .next ev u => .more ⟨[],ev.toList⟩ ⟨false,putSide s false u⟩
      | .yield w u => match receive true (s true) (.incoming w) with
        | .error e => .fail e
        | .ok v => .more ⟨[(false,w)],[]⟩ ⟨true,putSide (putSide s false u) true v⟩) := by
  unfold Ready.step
  cases eq : tick false (s false) <;> simp [eq]
  rename_i port state
  dsimp only [Bool.not]
  cases receive true (s true) (.incoming port) <;> rfl

private theorem step_true {T : Bool → Type} {R W Y F : Type} (tick : Ready.Ticks T W Y F)
    (receive : Ready.Admit T R W F) (s : PairState T) :
    Ready.step tick receive ⟨true,s⟩ = (match tick true (s true) with
      | .fail e => .fail e
      | .done u => .done (putSide s true u)
      | .next ev u => .more ⟨[],ev.toList⟩ ⟨true,putSide s true u⟩
      | .yield w u => match receive false (s false) (.incoming w) with
        | .error e => .fail e
        | .ok v => .more ⟨[(true,w)],[]⟩ ⟨false,putSide (putSide s true u) false v⟩) := by
  unfold Ready.step
  cases eq : tick true (s true) <;> simp [eq]
  rename_i port state
  dsimp only [Bool.not]
  cases receive false (s false) (.incoming port) <;> rfl

private theorem simulate [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (q : Cursor side M O S) :
    Machine.observedStep (Ready.step (ticks side h) (admit side)) Except.error (done side) (fused side q) =
      Sum.map (mapError diagnosticCause) (fused side) (WireAttempt.step side h q) := by
  obtain ⟨phase,s,w,n,ev⟩ := q
  cases phase with
  | waiting =>
    cases w with
    | nil =>
      cases st : s.stack <;>
        simp [fused,Machine.observedStep,step_true,step_false,ticks,offer,WireAttempt.step,
          WireAttempt.wait,done,st,Sum.map,mapError,diagnosticCause]
    | cons hd rest =>
      obtain ⟨b,p⟩ := hd
      cases b with
      | true =>
        cases st : s.stack <;>
          simp [fused,Machine.observedStep,step_true,step_false,ticks,offer,WireAttempt.step,
            WireAttempt.wait,done,st,Sum.map,mapError,diagnosticCause]
      | false =>
        cases p with
        | returned =>
          obtain ⟨stack,cells⟩ := s
          cases stack with
          | nil => rfl
          | cons t rest' =>
            cases t <;> simp [fused,Machine.observedStep,step_true,step_false,ticks,admit,offer,
              WireAttempt.step,WireAttempt.wait,WireAttempt.receive,acceptInput,Sum.map,
              mapError,publicCause,diagnosticCause,Bool.not_false,Bool.not_true]
        | call d =>
          cases ds : d.sender with
          | none =>
            simp [fused,Machine.observedStep,step_true,step_false,ticks,admit,offer,WireAttempt.step,
              WireAttempt.wait,WireAttempt.receive,acceptInput,authentic,ds,Sum.map,mapError,diagnosticCause]
          | some a =>
            cases dst : side d.target <;> cases src : side a <;>
              simp [fused,Machine.observedStep,step_true,step_false,ticks,admit,offer,WireAttempt.step,
                WireAttempt.wait,WireAttempt.receive,acceptInput,authentic,ds,src,dst,Sum.map,
                mapError,diagnosticCause,Bool.not_false,Bool.not_true]
  | active =>
    have terminal := stopped h s
    cases tick : localTick side true h s with
    | fail e =>
      cases e with
      | protocol =>
        simp [fused,Machine.observedStep,step_true,step_false,ticks,mapTick,tick,publicCause,
          WireAttempt.step,mapError,Sum.map,diagnosticCause]
      | handler reason =>
        rw [tick] at terminal
        obtain ⟨d,rest,stack⟩ := terminal
        simp [fused,Machine.observedStep,step_true,step_false,ticks,mapTick,tick,publicCause,
          WireAttempt.step,mapError,Sum.map,diagnosticCause,stack]
    | next x u =>
      simp [fused,Machine.observedStep,step_true,step_false,ticks,mapTick,tick,WireAttempt.step,Sum.map]
    | done u =>
      rw [tick] at terminal
      cases w <;> simp [fused,Machine.observedStep,step_true,step_false,ticks,mapTick,tick,done,
        WireAttempt.step,mapError,Sum.map,diagnosticCause,show u.stack = [] from terminal,Bool.not_false,Bool.not_true]
    | yield p u =>
      cases w with
      | nil =>
        cases p <;> simp [fused,Machine.observedStep,step_true,step_false,ticks,admit,admitScript,mapTick,tick,WireAttempt.step,WireAttempt.emission,Sum.map,mapError,diagnosticCause,Bool.not_false,Bool.not_true]
      | cons hd rest =>
        obtain ⟨b,offered⟩ := hd
        cases b <;> cases p <;> cases offered <;> simp [fused,Machine.observedStep,step_true,step_false,ticks,admit,admitScript,mapTick,tick,WireAttempt.step,WireAttempt.emission,Sum.map,mapError,diagnosticCause,Bool.not_false,Bool.not_true]
        split_ifs <;> simp [fused,mapError,diagnosticCause]

/-- Agreement on all offered words, before any fee or authorization policy:
a missing/foreign credential, a public handler refusal with its reason, and a
wire discrepancy remain distinguishable. A successful comparison checks both
endpoint rests and returns the complete public activation log and cells.
Equality in `Part` also includes silent local divergence. -/
theorem script_agreement [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (cells : SideCells side true S) (word : Word A M)
    (root : Request A M) :
    Part.map (observe side) (raw side h cells word root) =
      Part.map (mapError diagnosticCause) (WireAttempt.run side h cells word) := by
  rw [raw_eq_eval]
  have project : observe (M := M) (O := O) (E := E) (S := S) side =
      Machine.observeResult Except.error (done side) := by
    funext out
    cases out with
    | error => rfl
    | ok pair => obtain ⟨t,s⟩ := pair; rfl
  rw [project,Machine.map_eval]
  unfold WireAttempt.run WireAttempt.runFrom
  apply fix_commutes _ _ (fused side) (mapError diagnosticCause) _ (WireAttempt.start side cells word)
  intro q
  simp [simulate]

private theorem script_emits (side : A → Bool) {w u : Word A M} {p}
    (yes : offer (O := O) (E := E) side w = .yield p u) : w = (false,p) :: u := by
  cases w with
  | nil => cases yes
  | cons hd rest =>
    rcases hd with ⟨b,port⟩
    cases b <;> cases port <;> simp only [offer] at yes
    all_goals try contradiction
    all_goals try (cases yes; rfl)
    split at yes <;> cases yes; rfl

private theorem script_matches [DecidableEq A] [DecidableEq M] {w u : Word A M} {p}
    (yes : admitScript (E := E) w (.incoming p) = .ok u) : w = (true,p) :: u := by
  cases w with
  | nil => cases p <;> cases yes
  | cons head rest =>
    rcases head with ⟨b,offered⟩
    cases b <;> cases p <;> cases offered <;> simp [admitScript] at yes <;> try contradiction
    · split at yes
      · rename_i yesCall
        obtain ⟨_,rfl⟩ := yesCall
        cases yes
        rfl
      · contradiction
    · cases yes
      rfl

private theorem tail_suffix [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (q : Ready (State side M S)) :
    match Ready.step (ticks side h) (admit side) q with
    | .fail _ => True
    | .done s => q.states false = s false
    | .more tr v => q.states false = tr.wire ++ v.states false := by
  obtain ⟨b,s⟩ := q
  cases b with
  | false =>
    rw [step_false]
    simp only [ticks]
    cases eq : offer (E := E) (O := O) side (s false) with
    | done v =>
      cases w : s false with
      | nil => rw [w] at eq; cases eq; simp [w]
      | cons hd rest =>
        rw [w] at eq
        rcases hd with ⟨b,p⟩; cases b <;> cases p <;> simp only [offer] at eq <;> try contradiction
        split at eq <;> contradiction
    | next x v =>
      cases w : s false with
      | nil => rw [w] at eq; cases eq
      | cons hd rest =>
        rw [w] at eq
        rcases hd with ⟨b,p⟩; cases b <;> cases p <;> simp only [offer] at eq <;> try contradiction
        split at eq <;> contradiction
    | fail => trivial
    | yield p v =>
      cases en : admit (S := S) (E := E) side true (s true) (.incoming p) with
      | error => simp [en]
      | ok u => simpa [en,putSide,Bool.not] using script_emits side eq
  | true =>
    rw [step_true]
    cases act : ticks side h true (s true) with
    | fail => trivial
    | done v => simp [putSide]
    | next x v => simp [putSide]
    | yield p v =>
      cases en : admit (S := S) (E := E) side false (s false) (.incoming p) with
      | error => simp [en]
      | ok u => simpa [en,putSide] using script_matches en

/-- Before completion is projected, every successful interaction has consumed
exactly the prefix recorded by its real bidirectional transcript. This includes
an early-finishing peer with an unread suffix or a suspended public callback. -/
theorem consumed_wire [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (cells : SideCells side true S) (word root tr s)
    (mem : .ok (tr,s) ∈ raw side h cells word root) : word = tr.wire ++ s false := by
  rw [raw_eq_eval,Machine.mem_eval_iff] at mem
  have aux {q out} (r : Machine.Run (Ready.step (ticks side h) (admit side)) q out) {t final}
      (eq : out = .ok (t,final)) : q.states false = t.wire ++ final false := by
    induction r generalizing t final with
    | fail _ => cases eq
    | @done q f last =>
      cases eq
      have ok := tail_suffix side h q
      rw [last] at ok; exact ok
    | @more q t q' out more _ ih =>
      cases out with
      | error => cases eq
      | ok pair =>
        obtain ⟨v,u⟩ := pair
        cases eq
        have ok := tail_suffix side h q
        rw [more] at ok
        exact ok.trans (by simpa [List.append_assoc] using congrArg (t.wire ++ ·) (ih rfl))
  exact aux mem rfl

end LEE.Component.WireScript
