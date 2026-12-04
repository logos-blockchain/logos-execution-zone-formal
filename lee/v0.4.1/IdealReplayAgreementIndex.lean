import IdealReplayAgreementControl

/-! Administrative release replay pops are silent. At the root, finishing
takes a second pop. Inside a callback, matching a private close takes a
second pop. All other semantic transitions take one physical pop. -/
set_option autoImplicit false
namespace LEE.V041.IdealReplay
open WorkStack Tagged Tagged.PublicControl
open private LEE.V041.Tagged.PublicControl.config LEE.V041.Tagged.PublicControl.waitStack
  LEE.V041.Tagged.PublicControl.activeStack LEE.V041.Tagged.PublicControl.batch from TaggedPublicIndex
open Tagged.PublicControl (config waitStack activeStack batch)

private def physical (q : Control) := config q.phase q.staged q.offset

private inductive Hop {Q R : Type} (tick : Q → R ⊕ Q) (q : Q) (move : R ⊕ Q) : Prop where
  | one : tick q = move → Hop tick q move
  | two {m} : tick q = .inr m → tick m = move → Hop tick q move

private theorem pops (h : Handler) (w : List Token) (q : Control) :
    Hop (publicStep h w) (physical q) (Sum.map id physical (controlStep h w q)) := by
  obtain ⟨phase,s,i⟩ := q
  cases phase with
  | active a =>
    apply Hop.one
    cases a with
    | close k =>
      by_cases e : w[i]? = some .endPublic <;>
        simp [physical,config,activeStack,controlStep,publicStep,step,publicResume,e]
    | job j a =>
      cases j with
      | pub d =>
        cases hit : dispatch h .visible d s with
        | none => simp [physical,config,activeStack,controlStep,publicStep,step,publicDeliver,fire,hit]
        | some pair =>
          obtain ⟨u,sent⟩ := pair
          simp [physical,config,activeStack,controlStep,publicStep,step,publicDeliver,fire,hit,batch]
      | priv d =>
        cases e : w[i]? with
        | none => simp [physical,config,activeStack,controlStep,publicStep,step,publicDeliver,e]
        | some t =>
          cases t <;> simp [physical,config,activeStack,controlStep,publicStep,step,publicDeliver,e]
          split <;> rfl
  | wait k =>
    cases tok : w[i]? with
    | none =>
      cases k with
      | root =>
        apply Hop.two (m := ⟨[],s,i⟩)
        · simp [physical,config,waitStack,publicStep,step,publicResume,tok]
        · by_cases done_ : i = w.length <;> simp [controlStep,publicStep,step,tok,done_,List.getElem?_eq_none (Nat.le_refl w.length)]
      | callback a => exact .one (by simp [physical,config,waitStack,controlStep,publicStep,step,publicResume,tok])
    | some t =>
      cases t with
      | toPublic d =>
        apply Hop.one
        cases k <;> cases named : d.sender.isSome <;>
          simp [physical,config,waitStack,activeStack,controlStep,publicStep,step,publicResume,tok,named]
      | toPrivate d | endPublic | endPrivate =>
        cases k with
        | root =>
          apply Hop.two (m := ⟨[],s,i⟩)
          · simp [physical,config,waitStack,publicStep,step,publicResume,tok]
          · by_cases done_ : i = w.length <;> simp [controlStep,publicStep,step,tok,done_,List.getElem?_eq_none (Nat.le_refl w.length)]
        | callback a =>
          first
          | solve | apply Hop.one; simp [physical,config,waitStack,controlStep,publicStep,step,publicResume,tok]
          | apply Hop.two (m := ⟨.resume .endPrivate :: activeStack a,s,i⟩) <;>
                simp [physical,config,waitStack,controlStep,publicStep,step,publicResume,tok]

private theorem Hop.done {Q R : Type} {tick : Q → R ⊕ Q} {q r}
    (p : Hop tick q (.inl r)) : Graph tick q r := by
  cases p with
  | one eq => exact .stop eq
  | two first last => exact .next first (.stop last)
private theorem Hop.next {Q R : Type} {tick : Q → R ⊕ Q} {q n r}
    (p : Hop tick q (.inr n)) (tail : Graph tick n r) : Graph tick q r := by
  cases p with
  | one eq => exact .next eq tail
  | two first last => exact .next first (.next last tail)

private theorem Hop.shorter {Q R : Type} {tick : Q → R ⊕ Q} {q n r}
    (p : Hop tick q (.inr n)) (f : Nat) (ran : fuel tick f q = some r) :
    ∃ m < f, fuel tick m n = some r := by
  cases f with
  | zero => cases ran
  | succ f =>
    cases p with
    | one eq => exact ⟨f,by omega,by simpa [fuel,eq] using ran⟩
    | two first last =>
      cases f with
      | zero => simp [fuel,first] at ran
      | succ m => exact ⟨m,by omega,by simpa [fuel,first,last] using ran⟩

private theorem physical_iff {h w q out} :
    Graph (publicStep h w) (physical q) out ↔ Graph (controlStep h w) q out := by
  constructor
  · intro graph
    obtain ⟨n,ran⟩ := graph_iff_fuel.mp graph
    clear graph
    induction n using Nat.strong_induction_on generalizing q with
    | h n ih =>
      have hop := pops h w q
      cases e : controlStep h w q with
      | inl r =>
        rw [e] at hop
        have er := Part.mem_unique (mem_eval_iff.mpr (graph_iff_fuel.mpr ⟨n,ran⟩)) (mem_eval_iff.mpr hop.done)
        exact er ▸ Graph.stop e
      | inr q' =>
        rw [e] at hop
        obtain ⟨m,lt,tail⟩ := hop.shorter n ran
        exact .next e (ih m lt tail)
  · intro graph
    induction graph with
    | @stop q r e => exact (by simpa [e] using pops h w q : Hop _ _ (.inl _)).done
    | @next q q' r e _ ih => exact (by simpa [e] using pops h w q : Hop _ _ (.inr _)).next ih

theorem public_eq_control (h : Handler) (s : Side) (w : List Token) : Tagged.publicRun h s w = controlRun h s w := by
  apply Part.ext
  intro r
  exact mem_eval_iff.trans ((physical_iff (h := h) (w := w) (q := controlStart s)).trans mem_eval_iff.symm)

end LEE.V041.IdealReplay
