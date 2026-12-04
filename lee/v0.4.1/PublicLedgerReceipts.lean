import PublicLedgerHistory

/-! Recover funding mode, recipient and amount for each observed receipt, including
a zero-amount proof fee. The funding information comes from the fixed input envelope. -/
set_option autoImplicit false
namespace LEE.V041.PublicLedgerBridge
open PreparedLedger (Context Attempt release)
open SettlementAtomicity (Fault Ledger)
open Component (Open history)
open Component.PublicLedger (recover recover_receipt)

def funding {c : Context} (a : Attempt c.guest) : Ideal.Funding Nat :=
  match a.envelope.fallback with
  | some fb => .proof fb.crossing.recipient fb.crossing.amount
  | none => if a.envelope.externalFee then .external else .absent

def detailed (c : Context) : Open (Offered c) Receipt Empty (Nat → Nat) := fun s (a,ctl) =>
  Ideal.wireMachine FlatRefinement.side (fun actor => FlatRefinement.program (ReplaySettlement.erase c.guest) actor.val)
    encoding explain Fault.charged (events c.program c.guest) s
    ⟨FlatRefinement.ports a.preparation.word,ctl⟩

private theorem detailed_step {c : Context} {s : Ledger} {a : Attempt c.guest} {r t}
    (ran : .ok (r,t) ∈ release c s a) :
    ∃ rich, .ok (rich,view t) ∈ detailed c (view s) (a,guards c s a) ∧
      rich.outcome = r ∧ recover (funding (c := c) a) r = some rich := by
  have common : .ok (r,view t) ∈ machine c (view s) (a,guards c s a) := by
    rw [step_eq]; exact Part.mem_map _ ran
  change _ ∈ (detailed c (view s) (a,guards c s a)).map (Except.map observe) at common
  obtain ⟨answer,run,eq⟩ := (Part.mem_map_iff _).mp common
  cases answer with
  | error err => exact Empty.elim err
  | ok pair =>
    obtain ⟨rich,v⟩ := pair
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
    refine ⟨rich,run,rfl,?_⟩
    obtain ⟨⟨receipt,final⟩,actual,ok⟩ := (Part.mem_map_iff _).mp run
    cases ok
    exact recover_receipt _ _ _ _ _ _ actual

/-- The raw ideal machine produces one detailed receipt for every release receipt,
in order. Each is recovered from the actual envelope and the release receipt alone. -/
theorem detailed_history {c : Context} {s : Ledger} {offered : List (Offered c)} {rs t}
    (aligned : Aligned c s offered) (ran : .ok (rs,t) ∈ history (release c) s (offered.map Prod.fst)) :
    ∃ richer, .ok (richer,view t) ∈ history (detailed c) (view s) offered ∧
      richer.map Component.PublicLedger.Receipt.outcome = rs ∧
      offered.zipWith (fun a r => recover (funding (c := c) a.1) r) rs = richer.map some := by
  induction offered generalizing s rs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (Part.mem_some_iff.mp ran))
    exact ⟨[],Part.mem_some _,rfl,rfl⟩
  | cons arg rest ih =>
    obtain ⟨a,provided⟩ := arg
    obtain ⟨rfl,after⟩ := aligned
    obtain ⟨r,u,tail,first,later,rfl⟩ := Component.history_cons.mp ran
    obtain ⟨receipt,now,coarse,exactFee⟩ := detailed_step first
    obtain ⟨more,observed,outputs,classes⟩ := ih (after r u first) later
    exact ⟨receipt :: more,Component.history_cons.mpr ⟨_,_,_,now,observed,rfl⟩,
      by simp [coarse,outputs], by simp [exactFee,classes]⟩

end LEE.V041.PublicLedgerBridge
