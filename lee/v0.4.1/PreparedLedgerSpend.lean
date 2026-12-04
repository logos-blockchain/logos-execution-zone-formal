import PreparedLedger

/-! Lift the historical Merkle opening theorem through actual prepared attempts.
The proof interface opens only the spend rows that reached the ledger. A rejected
receipt contributes no rows and a fee-only revert can open its payer alone. -/
set_option autoImplicit false
namespace LEE.V041.PreparedLedger
open SpendBinding (Action Digest Hashing Preimage)
open SettlementAtomicity (Ledger Application)
open SettlementSpend (Trace Witnesses)

variable {D : Type}
abbrev OpenRows (c : Context) (D : Type) := Ledger → Attempt c.guest → Receipt → List (Action D)

def withOpenings (c : Context) (rows : OpenRows c D) :
    Component.Open (Attempt c.guest) (Receipt × List (Action D)) Empty Ledger := fun head a =>
  (release c head a).map (Except.map fun (receipt,next) => ((receipt,rows head a receipt),next))

/-- Open just the spend rows selected along these attempts. The next opening
is checked against the ledger that actually results from the previous one. -/
def SoundOpenings (c : Context) (h : Hashing D) (keys : Nat → Nat) (hash : Preimage → Nat)
    (rootId : D → Nat) (rows : OpenRows c D) : Ledger → List (Attempt c.guest) → Prop
  | _, [] => True
  | head, a :: rest => ∀ chosen out, Decision c head a chosen → Application c.root head chosen out →
      Witnesses h keys hash rootId head chosen out (rows head a (record head out).1) ∧
      SoundOpenings c h keys hash rootId rows (record head out).2 rest

private theorem record_durable (head : Ledger) (out : Result) :
    (record head out).2 = SettlementAtomicity.durable head out := by
  cases out <;> rfl

private theorem extend {c : Context} {h : Hashing D} {keys hash rootId rows} {start choices prior s inputs reports t}
    (sound : SoundOpenings c h keys hash rootId rows s inputs)
    (earlier : Trace h keys hash rootId c.root start choices prior s)
    (run : .ok (reports,t) ∈ Component.history (withOpenings c rows) s inputs) :
    ∃ ds now, Trace h keys hash rootId c.root start ds now t ∧ now.Perm (reports.flatMap Prod.snd ++ prior) := by
  induction inputs generalizing s reports choices prior with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (Part.mem_some_iff.mp run))
    exact ⟨_,_,earlier,by simp⟩
  | cons a rest ih =>
    obtain ⟨r,u,tail,first,more,rfl⟩ := Component.history_cons.mp run
    obtain ⟨answer,fired,eq⟩ := (Part.mem_map_iff _).mp first
    obtain ⟨out,settled,rfl⟩ := (Part.mem_map_iff _).mp fired
    obtain ⟨chosen,picked,application⟩ := atomic_iff.mpr settled
    cases eq
    obtain ⟨opens,later⟩ := sound _ _ picked application
    have batch := SettlementSpend.batch_of_application application opens
    rw [← record_durable] at batch
    obtain ⟨ds,now,trace,perm⟩ := ih later (.next earlier batch) more
    refine ⟨ds,now,trace,?_⟩
    simpa only [List.flatMap_cons,List.append_assoc] using
      perm.trans (List.perm_append_comm_assoc (tail.flatMap Prod.snd) (rows s a (record s out).1) prior)

/-- Every opened account version and publication occurrence appears at most once
in the chronological receipts, unless a checked path collides on this branch. -/
theorem spent_object_once_or_collision {c : Context} {h : Hashing D} {keys hash rootId rows s inputs reports t}
    (sound : SoundOpenings c h keys hash rootId rows s inputs)
    (run : .ok (reports,t) ∈ Component.history (withOpenings c rows) s inputs) :
    ((reports.flatMap Prod.snd).filterMap Action.resource).Nodup ∨
      ∃ a ∈ reports.flatMap Prod.snd, a.conflict h t.leaves := by
  obtain ⟨_,acts,trace,perm⟩ := extend sound (.initial (start := s)) run
  simp only [List.append_nil] at perm
  rcases SettlementSpend.at_most_once_or_collision trace with unique | ⟨a,mem,collision⟩
  · exact .inl ((perm.filterMap _).nodup_iff.mp unique)
  · exact .inr ⟨a,perm.mem_iff.mp mem,collision⟩

theorem symbolic_spent_object_once {c : Context} {keys hash rootId rows s inputs reports t}
    (sound : SoundOpenings c SpendBinding.symbolic keys hash rootId rows s inputs)
    (run : .ok (reports,t) ∈ Component.history (withOpenings c rows) s inputs) :
    ((reports.flatMap Prod.snd).filterMap Action.resource).Nodup := by
  obtain ⟨_,_,trace,perm⟩ := extend sound (.initial (start := s)) run
  simp only [List.append_nil] at perm
  exact (perm.filterMap _).nodup_iff.mp (SettlementSpend.symbolic_safety trace)

end LEE.V041.PreparedLedger
