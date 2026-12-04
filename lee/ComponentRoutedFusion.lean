import ComponentRouting
import ComponentRoutedLEE
import ComponentMachine

/-! # Routed saturation, one local scheduler tick at a time -/
set_option autoImplicit false
namespace LEE.Component.RoutedLEE

variable {K A M O E : Type} {S : A → Type} [DecidableEq K] [DecidableEq A]

abbrev States (place : A → K) (M : Type) (S : A → Type) := (k : K) → State place k M S

/-- Dispatch a packet to exactly one independently saturated leaf. -/
def flat (place : A → K) (h : Handlers A M O E S) :
    Routing.Node (Packet K A M) (Mark K A M O) (Failure E) (States place M S) := fun states p =>
  (leaf place p.1 h (states p.1) p).map (mapState (Function.update states p.1))

structure Ready (place : A → K) (M : Type) (S : A → Type) where
  owner : K
  states : States place M S

def acceptAt (place : A → K) (k : K) (q : State place k M S)
    (i : Input (Request A M) (Port (Delivery A M))) : Except (Failure E) (State place k M S) :=
  (acceptInput (member place k) true q.machine i).map (fun active => ⟨active, enter place q.callers i⟩)

/-- A yield parks the local state before admitting the destination's input.
Every crossing is marked once, by the sender. -/
def sessionStep (place : A → K) (h : Handlers A M O E S) (q : Ready place M S) :
    Machine.Move Empty (Mark K A M O) (Failure E) (Ready place M S) (States place M S) :=
  let k := q.owner
  let s := q.states
  let current := s k
  match localTick (member place k) true (fun a => h a.val) current.machine with
  | .fail e => .fail e
  | .done u => .done (Function.update s k ⟨u,current.callers⟩)
  | .next ev u => .more ⟨[], activations ev.toList⟩ ⟨k, Function.update s k ⟨u,current.callers⟩⟩
  | .yield p u => match destination place current.callers p with
    | none => .fail .protocol
    | some (dst,rest) =>
      let parked := Function.update s k ⟨u,rest⟩
      match acceptAt place dst (parked dst) (.incoming p) with
      | .error e => .fail e
      | .ok v => .more ⟨[], [.crossing k dst p]⟩ ⟨dst, Function.update parked dst v⟩

def packSession {I X F G : Type} : Machine.Result Empty X F G → Routing.Result I X F G
  | .error e => .error e
  | .ok (tr,s) => .ok (⟨tr.events,none⟩,s)

private abbrev Result (place : A → K) (M O E : Type) (S : A → Type) :=
  Machine.Result Empty (Mark K A M O) (Failure E) (States place M S)

private def Pending (place : A → K) (h : Handlers A M O E S)
    (s : States place M S) (p : Packet K A M) (out : Result place M O E S) : Prop :=
  match acceptAt place p.1 (s p.1) p.2 with
  | .error e => out = .error e
  | .ok v => Machine.Run (sessionStep place h) ⟨p.1, Function.update s p.1 v⟩ out

private def answer (place : A → K) (k : K) (s : States place M S) (callers : List K)
    (ans : Except (Failure E) (Burst (Port (Delivery A M)) (Delivery A M × O) × SideState (member place k) true M S)) :=
  mapState (Function.update s k) (finish place k callers ans)

private theorem mem_flat {place : A → K} {h : Handlers A M O E S} {k s i raw} :
    raw ∈ flat place h s (k,i) ↔ ∃ ans,
      (match acceptInput (member place k) true (s k).machine i with
       | .error e => ans = .error e
       | .ok active => LocalRun (localTick (member place k) true (fun a => h a.val)) active ans) ∧
      answer place k s (enter place (s k).callers i) ans = raw := by
  rw [flat, Part.mem_map_iff]
  constructor
  · rintro ⟨v, mem, rfl⟩
    obtain ⟨ans, path, rfl⟩ := (mem_leafLocal_iff ..).mp mem
    exact ⟨ans,path,rfl⟩
  · rintro ⟨ans,path,rfl⟩
    exact ⟨_, (mem_leafLocal_iff ..).mpr ⟨ans,path,rfl⟩, rfl⟩

private abbrev Cont (place : A → K) (M O E : Type) (S : A → Type) :=
  States place M S → Packet K A M → Result place M O E S → Prop

private def After {I X F G : Type} (next : G → I → Machine.Result Empty X F G → Prop) :
    Routing.Result I X F G → Machine.Result Empty X F G → Prop
  | .error e, out => out = .error e
  | .ok (⟨xs,none⟩,s), out => out = .ok (⟨[],xs⟩,s)
  | .ok (⟨xs,some i⟩,s), out => ∃ tail, next s i tail ∧ out = Machine.prepend ⟨[],xs⟩ tail

private theorem prefix_twice {X F G : Type} (xs ys : List X) (out : Machine.Result Empty X F G) :
    Machine.prepend ⟨[],xs⟩ (Machine.prepend ⟨[],ys⟩ out) = Machine.prepend ⟨[],xs ++ ys⟩ out := by
  cases out with
  | error => rfl
  | ok pair => obtain ⟨tr,s⟩ := pair; simp [Machine.prepend, List.append_assoc]

private theorem after_prepend {I X F G : Type} (next : G → I → Machine.Result Empty X F G → Prop)
    (xs : List X) (ans : Routing.Result I X F G) (out) :
    After next (Routing.prepend xs ans) out ↔
      ∃ tail, After next ans tail ∧ out = Machine.prepend ⟨[],xs⟩ tail := by
  cases ans with
  | error => simp [Routing.prepend, After, Machine.prepend]
  | ok pair =>
    obtain ⟨⟨ys,port⟩,s⟩ := pair
    cases port with
    | none => simp [Routing.prepend, After, Machine.prepend]
    | some i =>
      constructor
      · rintro ⟨r,more,rfl⟩
        exact ⟨_, ⟨r,more,rfl⟩, (prefix_twice _ _ _).symm⟩
      · rintro ⟨_, ⟨r,more,rfl⟩, rfl⟩
        exact ⟨r,more,prefix_twice _ _ _⟩

omit [DecidableEq A] in
private theorem answer_prefix (place : A → K) (k : K) (s : States place M S) (cs xs)
    (ans : Except (Failure E) (Burst (Port (Delivery A M)) (Delivery A M × O) × SideState (member place k) true M S)) :
    answer place k s cs (prefixBurst xs ans) = Routing.prepend (activations xs) (answer place k s cs ans) := by
  cases ans with
  | error => rfl
  | ok pair =>
    obtain ⟨⟨ys,port⟩,q⟩ := pair
    cases port with
    | none => simp [answer, finish, activations, prefixBurst, Routing.prepend, mapState, Except.map]
    | some w =>
      cases eq : destination place cs w with
      | none => simp [answer,finish,prefixBurst,Routing.prepend,mapState,Except.map,eq]
      | some val =>
        obtain ⟨dst,rest⟩ := val
        simp [answer,finish,prefixBurst,Routing.prepend,mapState,Except.map,activations,eq,List.append_assoc]

omit [DecidableEq A] in
private theorem answer_update (place : A → K) (k : K) (s : States place M S) (v cs)
    (ans : Except (Failure E) (Burst (Port (Delivery A M)) (Delivery A M × O) × SideState (member place k) true M S)) :
    answer place k (Function.update s k v) cs ans = answer place k s cs ans := by
  unfold answer
  cases finish place k cs ans with
  | error => rfl
  | ok pair => obtain ⟨_,u⟩ := pair; simp [mapState, Except.map, Function.update_idem]

private theorem resume_local {place : A → K} {h : Handlers A M O E S} {k m ans}
    (path : LocalRun (localTick (member place k) true (fun a => h a.val)) m ans)
    (s : States place M S) (cs : List K) {out}
    (after : After (Pending place h) (answer place k s cs ans) out) :
    Machine.Run (sessionStep place h) ⟨k,Function.update s k ⟨m,cs⟩⟩ out := by
  induction path generalizing out with
  | done fired =>
    change out = _ at after
    subst out
    exact .done (by simp [sessionStep, fired, Function.update_idem])
  | fail fired =>
    change out = _ at after
    subst out
    exact .fail (by simp [sessionStep, fired])
  | @yield q w u fired =>
    cases route : destination place cs w with
    | none =>
      simp [answer, finish, route, mapState, Except.map, After] at after
      subst out
      exact .fail (by simp [sessionStep, fired, route])
    | some target =>
      obtain ⟨dst,remaining⟩ := target
      simp [answer, finish, route, mapState, Except.map, After, activations] at after
      obtain ⟨tail, peer, rfl⟩ := after
      unfold Pending at peer
      let parked := Function.update s k (⟨u,remaining⟩ : State place k M S)
      cases ack : acceptAt (E := E) place dst (parked dst) (.incoming w) with
      | error e =>
        dsimp only [parked] at ack
        simp [ack] at peer
        subst tail
        exact .fail (by simp [sessionStep, fired, route, Function.update_idem, ack])
      | ok v =>
        dsimp only [parked] at ack
        simp [ack] at peer
        apply Machine.Run.more _ peer
        simp [sessionStep, fired, route, Function.update_idem, ack]
  | @next q ev u rest fired _ ih =>
    rw [answer_prefix] at after
    obtain ⟨tail, more, rfl⟩ := (after_prepend ..).mp after
    apply Machine.Run.more _ (ih more)
    simp [sessionStep, fired, Function.update_idem]

private theorem pending_of_flat {place : A → K} {h : Handlers A M O E S} {s p raw out}
    (turn : raw ∈ flat place h s p) (after : After (Pending place h) raw out) :
    Pending place h s p out := by
  obtain ⟨k,i⟩ := p
  obtain ⟨ans,path,rfl⟩ := mem_flat.mp turn
  unfold Pending
  cases ack : acceptInput (E := E) (member place k) true (s k).machine i with
  | error e =>
    rw [ack] at path
    subst ans
    simpa [acceptAt, ack, Except.map] using after
  | ok m =>
    rw [ack] at path
    simpa [acceptAt, ack, Except.map] using resume_local path s (enter place (s k).callers i) after

private theorem pack_prepend {I X F G : Type} (xs : List X) (out : Machine.Result Empty X F G) :
    packSession (I := I) (Machine.prepend ⟨[],xs⟩ out) = Routing.prepend xs (packSession out) := by
  cases out <;> rfl

private theorem pending_of_drive {place : A → K} {h : Handlers A M O E S} {s p raw}
    (run : Routing.Run (fun _ => true) (flat place h) s p raw) :
    ∃ out, packSession out = raw ∧ Pending place h s p out := by
  induction run with
  | reject member => exact ⟨.error _,rfl,pending_of_flat member rfl⟩
  | finish member => exact ⟨.ok (⟨[],_⟩,_),rfl,pending_of_flat member rfl⟩
  | leave _ impossible => contradiction
  | follow member _ _ ih =>
    obtain ⟨tail,rfl,resume⟩ := ih
    exact ⟨_,pack_prepend _ _,pending_of_flat member ⟨tail,resume,rfl⟩⟩

/- Decompose the single-tick machine at its first completion or yield. -/
private abbrev Continue (place : A → K) (h : Handlers A M O E S) : Cont place M O E S :=
  fun s p o => Routing.Run (fun _ => true) (flat place h) s p (packSession o)

private def Section (place : A → K) (h : Handlers A M O E S) (q : Ready place M S)
    (out : Result place M O E S) : Prop :=
  ∃ ans, LocalRun (localTick (member place q.owner) true (fun a => h a.val))
      (q.states q.owner).machine ans ∧
    After (Continue place h) (answer place q.owner q.states (q.states q.owner).callers ans) out

private theorem run_after {place : A → K} {h : Handlers A M O E S} {s p raw out}
    (mem : raw ∈ flat place h s p) (after : After (Continue place h) raw out) :
    Continue place h s p out := by
  cases raw with
  | error e =>
    subst out
    exact .reject mem
  | ok pair =>
    obtain ⟨⟨xs,port⟩,u⟩ := pair
    cases port with
    | none =>
      subst out
      exact .finish mem
    | some j =>
      obtain ⟨tail, peer, rfl⟩ := after
      have run := Routing.Run.follow mem (keep := fun _ => true) rfl peer
      cases tail with
      | error => exact run
      | ok pair => obtain ⟨tr,final⟩ := pair; exact run

private theorem after_admit {place : A → K} {h : Handlers A M O E S} {s k i v out}
    (ack : acceptAt (E := E) place k (s k) i = .ok v)
    (sectionRun : Section place h ⟨k, Function.update s k v⟩ out) : Continue place h s (k,i) out := by
  obtain ⟨ans,path,after⟩ := sectionRun
  cases ac : acceptInput (E := E) (member place k) true (s k).machine i with
  | error => simp [acceptAt, ac, Except.map] at ack
  | ok active =>
    simp [acceptAt, ac, Except.map] at ack
    subst v
    apply run_after (raw := answer place k s (enter place (s k).callers i) ans)
    · exact mem_flat.mpr ⟨_, by simpa [ac] using path, rfl⟩
    · simpa [answer_update] using after

private theorem rejected_admit {place : A → K} {h : Handlers A M O E S} {s k i e}
    (ack : acceptAt (E := E) place k (s k) i = .error e) :
    Continue place h s (k,i) (.error e) := by
  apply Routing.Run.reject
  apply mem_flat.mpr
  refine ⟨.error e, ?_, rfl⟩
  cases ac : acceptInput (E := E) (member place k) true (s k).machine i <;>
    simp [acceptAt, ac, Except.map] at ack ⊢
  exact ack.symm

private theorem of_session {place : A → K} {h : Handlers A M O E S} {q out}
    (run : Machine.Run (sessionStep place h) q out) : Section place h q out := by
  induction run with
  | @fail q e step =>
    obtain ⟨k,s⟩ := q
    cases act : localTick (member place k) true (fun a => h a.val) (s k).machine with
    | done | next => simp [sessionStep, act] at step
    | fail e' =>
      simp [sessionStep, act] at step
      subst e
      exact ⟨_, .fail act, rfl⟩
    | yield w u =>
      cases route : destination place (s k).callers w with
      | none =>
        simp [sessionStep, act, route] at step
        subst e
        exact ⟨_, .yield act, by simp [answer, finish, mapState, Except.map, route, After]⟩
      | some tgt =>
        obtain ⟨dst,cs⟩ := tgt
        cases ack : acceptAt (E:=E) place dst ((Function.update s k ⟨u,cs⟩) dst) (.incoming w) with
        | ok v => simp [sessionStep, act, route, ack] at step
        | error e' =>
          simp [sessionStep, act, route, ack] at step
          subst e
          refine ⟨_, .yield act, ?_⟩
          simp [answer, finish, mapState, Except.map, route, After, activations]
          exact ⟨.error e', rejected_admit ack, rfl⟩
  | @done q final step =>
    obtain ⟨k,s⟩ := q
    cases act : localTick (member place k) true (fun a => h a.val) (s k).machine with
    | fail | next => simp [sessionStep, act] at step
    | done u =>
      simp [sessionStep, act] at step
      subst final
      exact ⟨_, .done act, rfl⟩
    | yield w u =>
      cases route : destination place (s k).callers w with
      | none => simp [sessionStep, act, route] at step
      | some tgt =>
        obtain ⟨dst,cs⟩ := tgt
        cases ack : acceptAt (E:=E) place dst ((Function.update s k ⟨u,cs⟩) dst) (.incoming w) <;>
          simp [sessionStep, act, route, ack] at step
  | @more q t q' out step _ ih =>
    obtain ⟨k,s⟩ := q
    cases act : localTick (member place k) true (fun a => h a.val) (s k).machine with
    | fail | done => simp [sessionStep, act] at step
    | next ev u =>
      simp [sessionStep, act] at step
      obtain ⟨rfl,rfl⟩ := step
      obtain ⟨ans,path,after⟩ := ih
      refine ⟨_, .next act (by simpa using path), ?_⟩
      rw [answer_prefix]
      exact (after_prepend ..).mpr ⟨out, by simpa [answer_update] using after, rfl⟩
    | yield w u =>
      cases route : destination place (s k).callers w with
      | none => simp [sessionStep, act, route] at step
      | some tgt =>
        obtain ⟨dst,cs⟩ := tgt
        cases ack : acceptAt (E:=E) place dst ((Function.update s k ⟨u,cs⟩) dst) (.incoming w) with
        | error => simp [sessionStep, act, route, ack] at step
        | ok v =>
          simp [sessionStep, act, route, ack] at step
          obtain ⟨rfl,rfl⟩ := step
          refine ⟨_, .yield act, ?_⟩
          simp [answer, finish, mapState, Except.map, route, After, activations]
          exact ⟨out, after_admit ack ih, rfl⟩

/-- A full drive of the independently saturated leaves agrees as a partial
function with the single-tick session after ingress. This equality covers every
finite trace and end state, every defined error, and divergence. -/
theorem drive_eq_session (place : A → K) (h : Handlers A M O E S) (states : States place M S)
    (k : K) (i) {v} (accepted : acceptAt (E := E) place k (states k) i = .ok v) :
    Routing.drive (fun _ => true) (flat place h) states (k,i) =
      Part.map packSession (Machine.eval (sessionStep place h) ⟨k,Function.update states k v⟩) := by
  apply Part.ext
  intro result
  rw [Routing.mem_drive_iff, Part.mem_map_iff]
  constructor
  · intro run
    obtain ⟨out, eq, pending⟩ := pending_of_drive run
    exact ⟨out, Machine.mem_eval_iff.mpr (by simpa [Pending, accepted] using pending), eq⟩
  · rintro ⟨out,run,rfl⟩
    exact after_admit accepted (of_session (Machine.mem_eval_iff.mp run))

theorem drive_rejects_input (place : A → K) (h : Handlers A M O E S) (states : States place M S)
    (k : K) (i) {e} (rejected : acceptAt (E := E) place k (states k) i = .error e) :
    Routing.drive (fun _ => true) (flat place h) states (k,i) = Part.some (.error e) :=
  Part.eq_some_iff.mpr (Routing.mem_drive_iff.mpr (rejected_admit (h := h) rejected))

end LEE.Component.RoutedLEE
