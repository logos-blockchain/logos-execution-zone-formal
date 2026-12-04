import FlatSplitGuest

/-! # Scanning a tagged boundary word at the live public state

The public side reads the next call or callback-close from the word, runs its
own staged work stack, and checks its actual outgoing call or return against
the following token. Its input log is appended in execution order. The saved
public continuations are the local scheduler stack carried between bursts.
-/
set_option autoImplicit false
namespace LEE.V041.FlatSplit
open WorkStack (Actor Call Side Token)
open FlatRefinement (side program encode ports toDelivery localState logEntry PublicOrigins)
open Component (Port Delivery Plays)

private abbrev PublicState := Component.SideState side true Nat (fun _ => Nat)
private abbrev PublicPort := Port (Delivery Actor Nat)
private abbrev Log := List (Call × Nat)

private def ingress : Token → Option PublicPort
  | .toPublic d => some (.call (toDelivery (.pub d)))
  | .endPrivate => some .returned
  | _ => none

private def egress : Token → Option PublicPort
  | .toPrivate d => some (.call (toDelivery (.priv d)))
  | .endPublic => some .returned
  | _ => none

private abbrev burst (h : WorkStack.Handler) :=
  Component.saturate (S := fun _ => Nat) side true (fun actor => program h actor.val)

/-- The release receives a proven public call with a named sender. Its placement
is established by the producer of the boundary word, outside raw public replay. -/
private inductive PublicEnter : PublicState → PublicPort → PublicState → Prop where
  | incoming {stack cells d a} : d.sender = some a → side d.target = true →
      PublicEnter ⟨stack,cells⟩ (.call d) ⟨.issue d :: .sendReturn :: stack,cells⟩
  | returned {rest cells} : PublicEnter ⟨.awaitReturn :: rest,cells⟩ .returned ⟨rest,cells⟩

private def PublicGuestBurst (h : WorkStack.Handler) (s : PublicState) (input : PublicPort)
    (xs : List FlatRefinement.Event) (next : Option PublicPort) (u : PublicState) : Prop :=
  ∃ active, PublicEnter s input active ∧
    Component.LocalRun (guestTick h true) active (.ok (⟨xs,next⟩,u))

private def privateOrigin : PublicPort → Prop
  | .call d => ∃ n, d.sender = some (.hidden n)
  | .returned => True

private theorem ideal_ingress {h s p xs n u} (raw : PublicGuestBurst h s p xs n u)
    (origin : privateOrigin p) : GuestBurst h true s (.incoming p) xs n u := by
  obtain ⟨active,admitted,run⟩ := raw
  refine ⟨active,?_,run⟩
  cases admitted with
  | incoming _ home =>
    obtain ⟨id,hidden⟩ := origin
    exact .incoming hidden (by simp [side, Refinement.publicSide]) home
  | returned => exact .returned

private theorem public_ingress {h s p xs n u} (ideal : GuestBurst h true s (.incoming p) xs n u) :
    PublicGuestBurst h s p xs n u := by
  obtain ⟨active,admitted,run⟩ := ideal
  refine ⟨active,?_,run⟩
  cases admitted with
  | incoming sender _ home => exact .incoming sender home
  | returned => exact .returned

private theorem token_origin {w t p} (origins : PublicOrigins w) (atToken : t ∈ w)
    (input : ingress t = some p) : privateOrigin p := by
  cases t with
  | toPublic d => cases input; apply origins; exact atToken
  | endPrivate => cases input; trivial
  | toPrivate | endPublic => contradiction

private inductive Scan (h : WorkStack.Handler) : PublicState → List Token → Log → PublicState → Log → Prop where
  | idle {s log} : Scan h s [] log s log
  | finish {s t p log xs final} :
      ingress t = some p →
      PublicGuestBurst h s p xs none final →
      Scan h s [t] log final (log ++ xs.map logEntry)
  | step {s t p sent q xs u rest log final finalLog} :
      ingress t = some p →
      PublicGuestBurst h s p xs (some q) u →
      egress sent = some q →
      Scan h u rest (log ++ xs.map logEntry) final finalLog →
      Scan h s (t :: sent :: rest) log final finalLog

/-- Public replay starts and finishes with no saved public jobs. The caller
supplies its live public cells and prior input log, and an exact tagged word. -/
def Replay (h : WorkStack.Handler) (t : Side) (w : List Token) (t' : Side) : Prop :=
  Scan h (localState true t) w t.inputs (localState true t') t'.inputs

private theorem ingress_eq {t : Token} {p : PublicPort} :
    ingress t = some p ↔ encode t = (false,p) := by cases t <;> simp [ingress, encode]

private theorem egress_eq {t : Token} {p : PublicPort} :
    egress t = some p ↔ encode t = (true,p) := by cases t <;> simp [egress, encode]

private theorem to_play {h s w log final finalLog} (run : Scan h s w log final finalLog) (origins : PublicOrigins w) :
    ∃ chunks, Plays true (burst h) none s (ports w) chunks final ∧
      finalLog = log ++ chunks.flatten.map logEntry := by
  induction run with
  | idle => exact ⟨[], .idle, by simp⟩
  | finish token fired =>
    have valid := ideal_ingress fired (token_origin origins (by simp) token)
    exact ⟨_, by simpa [ports, ingress_eq.mp token] using Plays.receive (Plays.finish (guestBurst_iff.mp valid)), by simp⟩
  | @step s t p sent q xs u rest log final finalLog token fired checked _ ih =>
    have valid := ideal_ingress fired (token_origin origins (by simp) token)
    obtain ⟨chunks,tail,rfl⟩ := ih (by intro d incl; apply origins; simp [incl])
    refine ⟨xs :: chunks, ?_, ?_⟩
    · simpa [ports, ingress_eq.mp token, egress_eq.mp checked] using Plays.receive (Plays.send (guestBurst_iff.mp valid) tail)
    · simp [List.append_assoc]

private theorem waiting_cons {h s tag p w chunks final}
    (play : Plays true (burst h) none s ((tag,p)::w) chunks final) :
    tag = false ∧ Plays true (burst h) (some (.incoming p)) s w chunks final := by
  cases play with
  | receive tail => exact ⟨rfl,tail⟩

private theorem active_cons {h s i tag p w chunks final}
    (play : Plays true (burst h) (some i) s ((tag,p)::w) chunks final) :
    tag = true ∧ ∃ xs u rest, chunks = xs :: rest ∧ .ok (⟨xs,some p⟩,u) ∈ burst h s i ∧
      Plays true (burst h) none u w rest final := by
  cases play with
  | send fired tail => exact ⟨rfl,_,_,_,rfl,fired,tail⟩

private theorem of_play {h s w chunks final}
    (play : Plays true (burst h) none s (ports w) chunks final) (log : Log) :
    Scan h s w log final (log ++ chunks.flatten.map logEntry) := by
  match w with
  | [] =>
    cases play with
    | idle => simpa using Scan.idle (h := h) (s := s) (log := log)
  | t :: tokens =>
    obtain ⟨received,active⟩ := waiting_cons play
    have input := ingress_eq.mpr (Prod.ext received rfl)
    cases tokens with
    | nil =>
      cases active with
      | finish fired =>
        simpa using Scan.finish (log := log) input (public_ingress (guestBurst_iff.mpr fired))
    | cons sent rest =>
      obtain ⟨tag,xs,u,remaining,rfl,fired,tail⟩ := active_cons active
      have checked := egress_eq.mpr (Prod.ext tag rfl)
      have more := of_play (w := rest) tail (log ++ xs.map logEntry)
      simpa [List.append_assoc] using Scan.step input (public_ingress (guestBurst_iff.mpr fired)) checked more
termination_by w.length

/-- Any ideal public play can run through the release scanner. -/
theorem replay_of_sideAccepts {h : WorkStack.Handler} {t t' : Side} {w : List Token}
    (play : FlatRefinement.SideAccepts h true none t w t') : Replay h t w t' := by
  obtain ⟨chunks,run,logs⟩ := play
  unfold Replay
  rw [logs]
  exact of_play run t.inputs

/-- With all private-to-public senders authenticated, raw public replay and the
ideal public endpoint accept precisely the same word, final store, and log. -/
theorem replay_iff_play {h : WorkStack.Handler} {t t' : Side} {w : List Token} (origins : PublicOrigins w) :
    Replay h t w t' ↔ ∃ chunks, Plays true
      (Component.saturate side true (fun a => program h a.val)) none (localState true t)
      (ports w) chunks (localState true t') ∧ t'.inputs = t.inputs ++ chunks.flatten.map logEntry :=
  ⟨fun run => to_play run origins,replay_of_sideAccepts⟩

theorem replay_iff_sideAccepts {h : WorkStack.Handler} {t t' : Side} {w : List Token} (origins : PublicOrigins w) :
    Replay h t w t' ↔ FlatRefinement.SideAccepts h true none t w t' := replay_iff_play origins

namespace ReplayChecks

private def receiveCall : Call := ⟨some (.hidden 2),8,1⟩
private def sentCall (sender : Nat) : Call := ⟨some (.visible sender),3,12⟩
private def word (sender : Nat) : List Token :=
  [.toPublic receiveCall,.toPrivate (sentCall sender),.endPrivate,.endPublic]

private def actors : WorkStack.Handler
  | .visible 8, ⟨some (.hidden 2),8,1⟩, n => some ⟨n+1,[(.hidden 3,12)]⟩
  | _,_,_ => none

private def prior : Side := ⟨fun _ => 4,[(⟨none,1,0⟩,17)]⟩
private def after : Side := ⟨fun a => if a = 8 then 5 else 4, prior.inputs ++ [(receiveCall,4)]⟩
private def waiting : PublicState := ⟨[.awaitReturn,.sendReturn],(localState true after).cells⟩

private theorem fired : GuestBurst actors true (localState true prior)
    (.incoming (.call (toDelivery (.pub receiveCall)))) [(toDelivery (.pub receiveCall),4)]
    (some (.call (toDelivery (.priv (sentCall 8))))) waiting := by
  refine ⟨_, .incoming (a := .hidden 2) rfl (by decide) rfl, ?_⟩
  exact Component.LocalRun.next (tick := guestTick actors true)
    (q := ⟨[.issue (toDelivery (.pub receiveCall)),.sendReturn], (localState true prior).cells⟩)
    (x := some (toDelivery (.pub receiveCall),4))
    (out := .ok (⟨[],some (.call (toDelivery (.priv (sentCall 8))))⟩,waiting)) rfl (.yield rfl)

/-- Live public execution preserves the prior log, reads 4, stages 5, stamps the
callback with its own address 8, and resumes when the callback closes. -/
theorem live_callback : Replay actors prior (word 8) after := by
  apply Scan.step (p := .call (toDelivery (.pub receiveCall))) rfl (public_ingress fired) rfl
  apply Scan.step (p := .returned) rfl (xs := []) (u := localState true after)
  · exact ⟨_,.returned,.yield rfl⟩
  · rfl
  · exact .idle

/-- Changing only the claimed sender of the callback makes this public replay
impossible for every output state and log. -/
theorem wrong_callback_sender (out : Side) : ¬ Replay actors prior (word 9) out := by
  intro bad
  cases bad with
  | step input actual checked _ =>
    simp [ingress, egress] at input checked
    cases input
    cases checked
    have sameOrigin : privateOrigin (.call (toDelivery (.pub receiveCall))) := ⟨2,rfl⟩
    cases Part.mem_unique (guestBurst_iff.mp fired) (guestBurst_iff.mp (ideal_ingress actual sameOrigin))

private def publicCall : Call := ⟨some (.visible 8),8,1⟩
private def quiet : WorkStack.Handler
  | .visible 8, ⟨some (.visible 8),8,1⟩, n => some ⟨n+1,[]⟩
  | _,_,_ => none
private def quietAfter : Side := ⟨after.state,prior.inputs ++ [(publicCall,4)]⟩
private def quietWord : List Token := [.toPublic publicCall,.endPublic]

/-- The tagged standalone consumer dispatches a named visible sender on a
proven public call. The one public activation sees that sender, reads 4,
stages 5, and appends its exact input after the existing log. -/
theorem raw_accepts_visible_sender : Replay quiet prior quietWord quietAfter := by
  apply Scan.step (p := .call (toDelivery (.pub publicCall))) rfl
    (xs := [(toDelivery (.pub publicCall),4)]) (u := localState true quietAfter) (q := .returned)
  · refine ⟨_,.incoming (a := .visible 8) rfl rfl,?_⟩
    exact Component.LocalRun.next (tick := guestTick quiet true)
      (q := ⟨[.issue (toDelivery (.pub publicCall)),.sendReturn],(localState true prior).cells⟩)
      (x := some (toDelivery (.pub publicCall),4)) (out := .ok (⟨[],some .returned⟩,localState true quietAfter))
      rfl (.yield rfl)
  · rfl
  · exact .idle

/-- The same word has no ideal public play, for any starting or final public
cells and any projected input log. Its ingress already fails. -/
theorem ideal_refuses_visible_sender (start final : Side) :
    ¬ FlatRefinement.SideAccepts quiet true none start quietWord final := by
  rintro ⟨_,play,_⟩
  cases play with
  | receive active =>
    cases active with
    | send fired _ =>
      have localRun := (Component.mem_saturate_iff ..).mp fired
      contradiction

end ReplayChecks
end LEE.V041.FlatSplit
