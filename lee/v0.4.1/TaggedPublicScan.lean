import TaggedPublicControl
import FlatSplitReplay

/-! Correspondence between the public scanner's finite bursts and the tagged
public executor's explicit callback stack. Incoming proven calls need a named
sender. The outgoing callback checked on the wire is the actual stamped job. -/
set_option autoImplicit false
namespace LEE.V041.Tagged.PublicControl
open WorkStack FlatRefinement
open Component (Task SideState LocalRun)
open private LEE.V041.FlatSplit.Scan LEE.V041.FlatSplit.PublicEnter LEE.V041.FlatSplit.PublicGuestBurst
  LEE.V041.FlatSplit.ingress LEE.V041.FlatSplit.egress from FlatSplitReplay
open private LEE.V041.FlatSplit.ownCells LEE.V041.FlatSplit.placed LEE.V041.FlatSplit.taskOf from FlatSplitGuest
open FlatSplit (ownCells placed taskOf Scan PublicEnter PublicGuestBurst ingress egress guestTick GuestState GuestPort)

private def task (j : Job) : Task Actor Nat := .issue (toDelivery j)
mutual
private def waitStack : Wait → List (Task Actor Nat)
  | .root => []
  | .callback a => .awaitReturn :: activeStack a
private def activeStack : Active → List (Task Actor Nat)
  | .close k => .sendReturn :: waitStack k
  | .job j rest => task j :: activeStack rest
end

private def machine (frames : List (Task Actor Nat)) (s : Side) : GuestState true :=
  ⟨frames,(localState true s).cells⟩

private theorem fold_stack (jobs : List Job) (a : Active) :
    activeStack (jobs.foldr Active.job a) = jobs.map task ++ activeStack a := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih => simp [activeStack,ih]

private theorem public_tick (h : Handler) (s : Side) (d : Call) (a : Active) :
    guestTick h true (machine (activeStack (.job (.pub d) a)) s) =
      match dispatch h .visible d s with
      | none => .fail (.handler ())
      | some (u,sent) => .next (some (toDelivery (.pub d),s.state d.receiver))
          (machine (activeStack (sent.foldr Active.job a)) u) := by
  cases fired : h (.visible d.receiver) d (s.state d.receiver) <;>
    simp [guestTick,activeStack,machine,task,toDelivery,toCall,ownCells,placed,
      taskOf,localState,side,number,Refinement.publicSide,Refinement.number,
      dispatch,fired,fold_stack,Function.comp_def]
private theorem dispatched_log {h d s u sent} (fired : dispatch h .visible d s = some (u,sent)) :
    u.inputs = s.inputs ++ [(d,s.state d.receiver)] := by
  cases answer : h (.visible d.receiver) d (s.state d.receiver) with
  | none => simp [dispatch,answer] at fired
  | some r => simp [dispatch,answer] at fired; obtain ⟨rfl,_⟩ := fired; rfl

private inductive Outgoing (h : Handler) (q : GuestState true) (log : List (Call × Nat))
    (final : Side) : List Token → Prop where
  | finish {xs} : LocalRun (guestTick h true) q (.ok (⟨xs,none⟩,localState true final)) →
      final.inputs = log ++ xs.map logEntry → Outgoing h q log final []
  | send {xs p u t rest} :
      LocalRun (guestTick h true) q (.ok (⟨xs,some p⟩,u)) → egress t = some p →
      Scan h u rest (log ++ xs.map logEntry) (localState true final) final.inputs →
      Outgoing h q log final (t :: rest)

private def Implements (h : Handler) (s : Side) (w : List Token) (v : Side) : Phase → Prop
  | .wait k => Scan h (machine (waitStack k) s) w s.inputs (localState true v) v.inputs
  | .active a => Outgoing h (machine (activeStack a) s) s.inputs v w

private theorem start_burst {h q t p active w log final} (entry : ingress t = some p)
    (admit : PublicEnter q p active) (tail : Outgoing h active log final w) :
    Scan h q (t :: w) log (localState true final) final.inputs := by
  cases tail with
  | finish run logs => rw [logs]; exact .finish entry ⟨_,admit,run⟩
  | send run out more => exact .step entry ⟨_,admit,run⟩ out more

private theorem before_fire {h d a s u sent w v} (fired : dispatch h .visible d s = some (u,sent))
    (tail : Implements h u w v (.active (sent.foldr Active.job a))) :
    Implements h s w v (.active (.job (.pub d) a)) := by
  let e : Event := (toDelivery (.pub d),s.state d.receiver)
  have step : guestTick h true (machine (activeStack (.job (.pub d) a)) s) =
      .next (some e) (machine (activeStack (sent.foldr Active.job a)) u) := by rw [public_tick,fired]
  have logs (xs : List Event) :
      s.inputs ++ (e :: xs).map logEntry = u.inputs ++ xs.map logEntry := by
    simp [dispatched_log fired,e,logEntry,toCall,toDelivery,number,Refinement.number]
  cases tail with
  | finish run eq =>
    apply Outgoing.finish (xs := e :: _)
    · exact LocalRun.next (out := .ok _) step run
    · rw [logs,eq]; rfl
  | send run out more =>
    apply Outgoing.send (xs := e :: _) (LocalRun.next (out := .ok _) step run) out
    rwa [logs]

private theorem run_implies_scan {h phase s w v} (run : Run h phase s w v) :
    Implements h s w v phase := by
  induction run with
  | done => exact Scan.idle
  | @incoming k s d w v named _ ih =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp named
    exact start_burst (t := .toPublic d) rfl (PublicEnter.incoming (a := a) ha rfl) ih
  | resume _ ih => exact start_burst (t := .endPrivate) rfl PublicEnter.returned ih
  | fire fired _ ih => exact before_fire fired ih
  | callback _ _ ih => exact Outgoing.send (xs := []) (.yield rfl) rfl (by simpa using ih)
  | close _ ih => exact Outgoing.send (xs := []) (.yield rfl) rfl (by simpa using ih)

private def namedJob : Job → Prop
  | .pub _ => True
  | .priv d => d.sender.isSome = true

mutual
private def validWait : Wait → Prop
  | .root => True
  | .callback a => validActive a
private def validActive : Active → Prop
  | .close k => validWait k
  | .job j a => namedJob j ∧ validActive a
end

private theorem valid_children {h d s u sent} (fired : dispatch h .visible d s = some (u,sent))
    (a : Active) (valid : validActive a) : validActive (sent.foldr Active.job a) := by
  cases answer : h (.visible d.receiver) d (s.state d.receiver) with
  | none => simp [dispatch,answer] at fired
  | some r =>
    simp [dispatch,answer] at fired
    obtain ⟨_,rfl⟩ := fired
    induction r.sends with
    | nil => exact valid
    | cons head rest ih =>
      obtain ⟨actor,msg⟩ := head
      exact ⟨by cases actor <;> simp [enqueue,namedJob],ih⟩

private def Continue (h : Handler) (s : Side) (xs : List Event) (p : Option GuestPort)
    (q : GuestState true) (w : List Token) (v : Side) : Prop :=
  ∀ (tag : Token) (port : GuestPort) (k : Wait) (u : Side), p = some port →
    q = machine (waitStack k) u → u.inputs = s.inputs ++ xs.map logEntry →
    validWait k → egress tag = some port → ∃ rest, w = tag :: rest ∧ Run h (.wait k) u rest v

/-- Reading a genuine burst reconstructs each local firing before its first wire edge.
The active grammar always contains an outstanding close, so it cannot finish silently. -/
private theorem lift_active {h : Handler} (a : Active) (s : Side) (valid : validActive a)
    {xs p q w v} (run : LocalRun (guestTick h true) (machine (activeStack a) s) (.ok (⟨xs,p⟩,q)))
    (remainder : Continue h s xs p q w v) : Run h (.active a) s w v := by
  rw [Component.localRun_iff] at run
  cases a with
  | close k =>
    change @Except.ok (Component.Failure Unit) _ ((⟨xs,p⟩ : Component.Burst GuestPort Event),q) = Except.ok (⟨[],some .returned⟩,machine (waitStack k) s) at run
    cases run
    obtain ⟨rest,rfl,tail⟩ := remainder .endPublic _ k s rfl rfl (by simp) valid rfl
    exact .close tail
  | job j a =>
    rcases valid with ⟨head,ready⟩
    cases j with
    | priv d =>
      change @Except.ok (Component.Failure Unit) _ ((⟨xs,p⟩ : Component.Burst GuestPort Event),q) = Except.ok (⟨[],some (.call (toDelivery (.priv d)))⟩,
        machine (waitStack (.callback a)) s) at run
      cases run
      obtain ⟨rest,rfl,tail⟩ := remainder (.toPrivate d) _ (.callback a) s rfl rfl (by simp) ready rfl
      exact .callback head tail
    | pub d =>
      rw [public_tick] at run
      cases fired : dispatch h .visible d s with
      | none => simp [fired] at run
      | some pair =>
        obtain ⟨u,sent⟩ := pair
        rw [fired] at run
        obtain ⟨out,tail,eq⟩ := run
        cases out with
        | error => contradiction
        | ok pair =>
          obtain ⟨⟨ys,next⟩,q'⟩ := pair
          cases eq
          apply Run.fire fired (lift_active (sent.foldr Active.job a) u (valid_children fired a ready) tail ?_)
          intro tag port k state matching same logs allowed emitted
          apply remainder tag port k state matching same _ allowed emitted
          rw [logs,dispatched_log fired]
          simp [logEntry,toCall,toDelivery,number,Refinement.number]
termination_by xs.length
decreasing_by
  have eq : (toDelivery (.pub d),s.state d.receiver) :: ys = xs := by assumption
  rw [← eq]; simp

private theorem entered_call {s p active} (entry : PublicEnter s p active) :
    ∀ d, p = .call d → d.sender.isSome = true ∧ active = ⟨.issue d :: .sendReturn :: s.stack,s.cells⟩ := by
  cases entry with
  | incoming named _ => rintro d eq; cases eq; exact ⟨Option.isSome_iff_exists.mpr ⟨_,named⟩,rfl⟩
  | returned => intro d eq; contradiction

private theorem from_ingress {h : Handler} (k : Wait) (s : Side) (valid : validWait k)
    {t p active w v} (input : ingress t = some p) (entered : PublicEnter (machine (waitStack k) s) p active)
    (go : ∀ a, active = machine (activeStack a) s → validActive a → Run h (.active a) s w v) :
    Run h (.wait k) s (t :: w) v := by
  cases t with
  | toPublic d =>
    obtain ⟨named,activeEq⟩ := entered_call entered _ (Option.some.inj input).symm
    exact .incoming named (go (.job (.pub d) (.close k)) activeEq ⟨trivial,valid⟩)
  | endPrivate =>
    cases input
    cases k with
    | root => cases entered
    | callback a => cases entered; exact .resume (go a rfl valid)
  | toPrivate | endPublic => contradiction

private theorem egress_unique {l r p} (x : egress l = some p) (y : egress r = some p) : l = r := by
  cases l <;> cases r <;> simp [egress,toDelivery] at x y ⊢ <;> try subst p
  all_goals simp_all [toDelivery]
  repeat' cases_type Call
  simp_all

private theorem equal_sides {k s v} (cells : machine (waitStack k) s = localState true v)
    (logs : s.inputs = v.inputs) : k = Wait.root ∧ s = v := by
  cases k with
  | callback a => cases cells
  | root =>
    have points (i : Nat) : s.state i = v.state i :=
      congrArg (fun q : GuestState true => q.cells ⟨.visible i,rfl⟩) cells
    refine ⟨rfl,?_⟩
    cases s; cases v
    exact congrArg₂ Side.mk (funext points) logs

private theorem scan_implies_run {h q w log final finalLog}
    (scan : Scan h q w log final finalLog) : ∀ (k : Wait) (s v : Side), q = machine (waitStack k) s →
      log = s.inputs → final = localState true v → finalLog = v.inputs → validWait k → Run h (.wait k) s w v := by
  induction scan with
  | idle =>
    rintro k s v rfl rfl cells logs _
    obtain ⟨rfl,rfl⟩ := equal_sides cells logs
    exact .done
  | finish input burst =>
    rintro k s v rfl rfl _ _ valid
    obtain ⟨active,enter,steps⟩ := burst
    apply from_ingress k s valid input enter
    intro a same ready; rw [same] at steps
    apply lift_active a s ready steps
    intro _ _ _ _ eq; contradiction
  | step input burst sent _ ih =>
    rintro k s v rfl rfl endState endLog valid
    obtain ⟨active,enter,steps⟩ := burst
    apply from_ingress k s valid input enter
    intro a same ready; rw [same] at steps
    apply lift_active a s ready steps
    intro tag port caller next eq machineEq logs allowed emitted
    cases eq
    obtain rfl := egress_unique sent emitted
    exact ⟨_,rfl,ih caller next v machineEq logs.symm endState endLog allowed⟩

/-- No origin assumption is imposed on raw inbound proven calls. The callback origin
guard in `Run` is discharged solely from children stamped by real public dispatch. -/
theorem root_run_iff_replay (h : Handler) (s : Side) (w : List Token) (v : Side) :
    Run h (.wait .root) s w v ↔ FlatSplit.Replay h s w v :=
  ⟨fun run => run_implies_scan run,fun scan => scan_implies_run scan .root s v rfl rfl rfl rfl trivial⟩

end LEE.V041.Tagged.PublicControl
