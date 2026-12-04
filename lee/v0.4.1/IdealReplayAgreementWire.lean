import IdealReplayAgreementCore
import IdealReplayAgreementIndex
import TaggedPublicScan

/-! First-failure comparison of the ordinary ideal endpoint (own cells,
own work stack, and offered wire) with the release's indexed public replay.
The common word contains no inbound call with a forged public origin. An
absent sender may still occur and is diagnosed identically on both sides. -/
set_option autoImplicit false
namespace LEE.V041.IdealReplay
open WorkStack FlatRefinement Tagged
open Tagged.PublicControl (Wait Active Phase)
open private LEE.V041.Tagged.PublicControl.waitStack LEE.V041.Tagged.PublicControl.activeStack
  LEE.V041.Tagged.PublicControl.machine LEE.V041.Tagged.PublicControl.public_tick
  LEE.V041.Tagged.PublicControl.dispatched_log LEE.V041.Tagged.PublicControl.task from TaggedPublicScan
open Tagged.PublicControl (waitStack activeStack machine public_tick dispatched_log task)
open Component.WireAttempt (Diagnostic)

def Authentic (w : List Token) : Prop := ∀ d, Token.toPublic d ∈ w →
  d.sender = none ∨ ∃ n, d.sender = some (.hidden n)

theorem authentic_of_publicOrigins {w} (origins : PublicOrigins w) : Authentic w :=
  fun d mem => .inr (origins d mem)

private def cur (phase : Phase) (s : Side) (rest : List Token) (i : Nat) (es : List Event) : EndpointCursor :=
  match phase with
  | .wait k => ⟨.waiting,machine (waitStack k) s,ports rest,i,es⟩
  | .active a => ⟨.active,machine (activeStack a) s,ports rest,i,es⟩

private abbrev wireStep (h : Handler) : EndpointCursor → EndpointResult ⊕ EndpointCursor := Component.WireAttempt.step side (fun a => program h a.val)
private abbrev traceOK (prior : List (Call × Nat)) (s : Side) (es : List Event) := s.inputs = prior ++ es.map logEntry

private inductive Aligned (prior : List (Call × Nat)) (w : List Token) : Control → EndpointCursor → Prop where
  | mk {pre rest phase s es} : w = pre ++ rest → Authentic rest → traceOK prior s es →
      Aligned prior w ⟨phase,s,pre.length⟩ (cur phase s rest pre.length es)

private inductive Match (prior : List (Call × Nat)) (w : List Token) :
    (Answer ⊕ Control) → (EndpointResult ⊕ EndpointCursor) → Prop where
  | done {r x} : observe prior x = tagResult r → Match prior w (.inl r) (.inl x)
  | more {q i} : Aligned prior w q i → Match prior w (.inr q) (.inr i)

private theorem next {prior pre rest ph s es} (orig : Authentic rest) (ok : traceOK prior s es) :
    Match prior (pre++rest) (.inr ⟨ph,s,pre.length⟩) (.inr (cur ph s rest pre.length es)) :=
  .more (.mk rfl orig ok)

private theorem consume {prior pre t rest ph s es} (orig : Authentic (t::rest)) (ok : traceOK prior s es) :
    Match prior (pre++t::rest) (.inr ⟨ph,s,pre.length+1⟩) (.inr (cur ph s rest (pre.length+1) es)) := by
  have tail : Authentic rest := fun d mem => orig d (by simp [mem])
  have linked := Aligned.mk (prior := prior) (w := pre++t::rest) (pre := pre++[t]) (phase := ph)
    (by simp) tail ok
  exact .more (by simpa using linked)

private theorem succeed {prior : List (Call × Nat)} {s : Side} {es : List Event}
     (ok : traceOK prior s es) (w : List Token) :
    Match prior w (.inl (.ok s)) (.inl (.ok (es,(localState true s).cells))) := by
  apply Match.done
  obtain ⟨cell,logs⟩ := s
  simpa [observe,tagResult,localState,number,Refinement.number] using ok.symm

private theorem lookup (pre rest : List Token) : (pre++rest)[pre.length]? = rest.head? := by
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,← List.head?_eq_getElem?]

private theorem send_eq (d e : Call) :
    decide (toDelivery (.priv d) = toDelivery (.priv e)) = (d == e) := by
  by_cases same : d = e
  · simp [same]
  · have distinct : toDelivery (.priv d) ≠ toDelivery (.priv e) := fun eq => same (congrArg toCall eq)
    simp [same,distinct,beq_eq_false_iff_ne.mpr]

private theorem matching {prior w q v} (aligned : Aligned prior w q v) (h : Handler) :
    Match prior w (controlStep h w q) (wireStep h v) := by
  obtain ⟨rfl,orig,logs⟩ := aligned
  rename_i pre rest ph s es
  cases ph with
  | wait k =>
    cases rest with
    | nil =>
      cases k with
      | root =>
        simpa [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.wait,
          waitStack,machine,ports,List.getElem?_eq_none (Nat.le_refl pre.length)] using
          (succeed logs pre)
      | callback a =>
        simp [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.wait,
          waitStack,machine,ports,List.getElem?_eq_none (Nat.le_refl pre.length)]
        exact .done rfl
    | cons t rest =>
      cases t with
      | toPublic d =>
        have cases_ := orig d (by simp)
        rcases cases_ with no | ⟨who,from_⟩
        · cases k <;>
            simp [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.wait,
              Component.WireAttempt.receive,Component.acceptInput,waitStack,machine,ports,encode,toDelivery,
              side,Refinement.publicSide,lookup,no] <;> exact .done rfl
        · have advance := consume (pre := pre) (ph := .active (.job (.pub d) (.close k))) orig logs
          cases k <;>
            simpa [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.wait,
              Component.WireAttempt.receive,Component.acceptInput,waitStack,activeStack,task,machine,
              ports,encode,toDelivery,side,Refinement.publicSide,lookup,from_] using advance
      | toPrivate d | endPublic =>
        cases k <;>
          simp [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.wait,
            waitStack,machine,ports,encode,lookup] <;> exact .done rfl
      | endPrivate =>
        cases k with
        | root =>
          simp [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.wait,
            waitStack,machine,ports,encode,lookup]
          exact .done rfl
        | callback a =>
          simpa [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.wait,
            Component.WireAttempt.receive,Component.acceptInput,waitStack,activeStack,machine,ports,
            encode,lookup] using (consume (pre := pre) (ph := .active a) orig logs)
  | active a =>
    cases a with
    | close k =>
      have tick : Component.localTick side true (fun a => program h a.val)
          (machine (activeStack (.close k)) s) = .yield .returned (machine (waitStack k) s) := rfl
      cases rest with
      | nil =>
        simp [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.emission,
          tick,ports,List.getElem?_eq_none]; exact .done rfl
      | cons t rest =>
        cases t <;> simp [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.emission,
          tick,ports,encode,lookup] <;> first | exact .done rfl | exact consume orig logs
    | job j a =>
      cases j with
      | pub d =>
        have tick := (FlatSplit.guestTick_eq h true (machine (activeStack (.job (.pub d) a)) s)).symm.trans
          (public_tick h s d a)
        cases hit : dispatch h .visible d s with
        | none =>
          simp [controlStep,wireStep,cur,Component.WireAttempt.step,tick,hit]
          exact .done rfl
        | some pair =>
          obtain ⟨u,children⟩ := pair
          let e : Event := (toDelivery (.pub d),s.state d.receiver)
          have newLog : traceOK prior u (es++[e]) := by
            simp [traceOK,dispatched_log hit,logs,e,logEntry,toDelivery,toCall,number,Refinement.number]
          simpa [controlStep,wireStep,cur,Component.WireAttempt.step,tick,hit,e] using
            (next (pre := pre) (ph := .active (children.foldr Active.job a)) orig newLog)
      | priv d =>
        have tick : Component.localTick side true (fun a => program h a.val)
          (machine (activeStack (.job (.priv d) a)) s) =
          .yield (.call (toDelivery (.priv d))) (machine (waitStack (.callback a)) s) := rfl
        cases rest with
        | nil =>
          simp [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.emission,
            tick,ports,List.getElem?_eq_none]; exact .done rfl
        | cons t rest =>
          cases t with
          | toPublic e | endPublic | endPrivate =>
            simp [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.emission,
              tick,ports,encode,lookup]; exact .done rfl
          | toPrivate e =>
            have src : (toDelivery (.priv d)).sender = d.sender := rfl
            by_cases guard : d.sender.isSome && d == e
            · simpa [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.emission,
                tick,ports,encode,lookup,send_eq,src,guard] using
                (consume (pre := pre) (ph := .wait (.callback a)) orig logs)
            · simp [controlStep,cur,wireStep,Component.WireAttempt.step,Component.WireAttempt.emission,
                tick,ports,encode,lookup,send_eq,src,guard]; exact .done rfl


private abbrev WireRun (h : Handler) : EndpointCursor → EndpointResult → Prop := Component.WireAttempt.Run side (fun a => program h a.val)

private theorem from_control {h prior w q r} (run : Graph (controlStep h w) q r) {v}
    (aligned : Aligned prior w q v) : ∃ x, WireRun h v x ∧ observe prior x = tagResult r := by
  induction run generalizing v with
  | stop eq =>
    have m := matching aligned h
    rw [eq] at m
    cases e : wireStep h v with
    | inr => rw [e] at m; cases m
    | inl x => rw [e] at m; cases m with | done same => exact ⟨x,.stop e,same⟩
  | next eq _ ih =>
    have m := matching aligned h
    rw [eq] at m
    cases e : wireStep h v with
    | inl => rw [e] at m; cases m
    | inr v' =>
      rw [e] at m
      cases m with
      | more rel =>
        obtain ⟨x,ran,same⟩ := ih rel
        exact ⟨x,.next e ran,same⟩

private theorem from_wire {h prior w v x} (run : WireRun h v x) {q} (aligned : Aligned prior w q v) :
    ∃ r, Graph (controlStep h w) q r ∧ observe prior x = tagResult r := by
  induction run generalizing q with
  | stop eq =>
    have m := matching aligned h
    change wireStep h _ = _ at eq
    rw [eq] at m
    cases e : controlStep h w q with
    | inr => rw [e] at m; cases m
    | inl r => rw [e] at m; cases m with | done same => exact ⟨r,.stop e,same⟩
  | next eq _ ih =>
    have m := matching aligned h
    change wireStep h _ = _ at eq
    rw [eq] at m
    cases e : controlStep h w q with
    | inl => rw [e] at m; cases m
    | inr q' =>
      rw [e] at m
      cases m with
      | more rel =>
        obtain ⟨r,ran,same⟩ := ih rel
        exact ⟨r,.next e ran,same⟩

/-- Equality of partial outcomes includes both directions of divergence.
Raw private sender provenance is needed because the ideal endpoint validates
each inbound sender while a release replay trusts the proved presentation. -/
theorem independent_eq_tagged (h : Handler) (s : Side) (w : List Token) (orig : Authentic w) :
    independent h s w = (Tagged.publicRun h s w).map tagResult := by
  rw [public_eq_control]
  have aligned : Aligned s.inputs w (controlStart s)
      (Component.WireAttempt.start side (localState true s).cells (ports w)) :=
    Aligned.mk (pre := []) (phase := .wait .root) (es := []) rfl orig (by simp [traceOK])
  apply Part.ext
  intro result
  change result ∈ Part.map (observe s.inputs) (endpoint h s w) ↔ _
  rw [Part.mem_map_iff,Part.mem_map_iff]
  constructor
  · rintro ⟨x,exec,rfl⟩
    obtain ⟨r,run,same⟩ := from_wire ((Component.WireAttempt.mem_run_iff ..).mp exec) aligned
    exact ⟨r,mem_eval_iff.mpr run,same.symm⟩
  · rintro ⟨r,exec,rfl⟩
    obtain ⟨x,run,same⟩ := from_control (mem_eval_iff.mp exec) aligned
    exact ⟨x,(Component.WireAttempt.mem_run_iff ..).mpr run,same⟩

theorem tagResult_injective : Function.Injective tagResult := by
  intro a b eq
  cases a <;> cases b <;> simp_all [tagResult]

theorem tagged_iff_independent {h s w raw} (orig : Authentic w) :
    raw ∈ Tagged.publicRun h s w ↔ tagResult raw ∈ independent h s w := by
  rw [independent_eq_tagged _ _ _ orig,Part.mem_map_iff]
  exact ⟨fun run => ⟨_,run,rfl⟩,fun ⟨_,run,eq⟩ => (tagResult_injective eq) ▸ run⟩

/-- Read the original ideal diagnostic directly. The projection retains stored
offsets on both release mismatch variants and actor identity on handler refusal. -/
theorem first_error_iff {h s w reason} (orig : Authentic w) :
    .error reason ∈ Tagged.publicRun h s w ↔
      ∃ d, .error d ∈ endpoint h s w ∧ diagnostic d = .inl reason := by
  rw [tagged_iff_independent orig,independent,Part.mem_map_iff]
  constructor
  · rintro ⟨raw,run,eq⟩
    cases raw with
    | ok pair => obtain ⟨_,_⟩ := pair; cases eq
    | error d => exact ⟨d,run,Except.error.inj eq⟩
  · rintro ⟨d,run,eq⟩
    exact ⟨_,run,congrArg Except.error eq⟩

theorem cross_message_mismatch_at {h s w n} (orig : Authentic w) :
    .error (.crossMessageMismatch n) ∈ Tagged.publicRun h s w ↔
      .error ⟨n,.crossMessageMismatch⟩ ∈ endpoint h s w := by
  rw [first_error_iff orig]
  constructor
  · rintro ⟨⟨offset,kind⟩,run,eq⟩
    cases kind <;> simp [diagnostic] at eq
    subst offset; exact run
  · intro run; exact ⟨_,run,rfl⟩

theorem undefined_iff {h s w} (orig : Authentic w) :
    Tagged.publicRun h s w = Part.none ↔ endpoint h s w = Part.none := by
  have eq := independent_eq_tagged h s w orig
  change Part.map (observe s.inputs) (endpoint h s w) = _ at eq
  constructor <;> intro empty
  · rw [empty,Part.map_none] at eq
    apply Part.ext; intro x; simp only [Part.not_mem_none,iff_false]
    intro ran
    have bad := Part.mem_map (observe s.inputs) ran
    rw [eq] at bad
    exact Part.not_mem_none _ bad
  · rw [empty,Part.map_none] at eq
    apply Part.ext; intro x; simp only [Part.not_mem_none,iff_false]
    intro ran
    have bad := Part.mem_map tagResult ran
    rw [← eq] at bad
    exact Part.not_mem_none _ bad

end LEE.V041.IdealReplay
