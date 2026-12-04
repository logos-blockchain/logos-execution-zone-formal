import PublicLedgerSelection

/-! # Project prepared release histories onto the independent public ledger

A common head supplies the admission, support, and preflight answers for each
attempt. Only hidden checks are synchronized. The ideal executes its own
public endpoint and independently computes the public main and fee successors. -/
set_option autoImplicit false
namespace LEE.V041.PublicLedgerBridge
open PreparedLedger (Context Attempt envelopeAt release)
open SettlementAtomicity (Ledger Fault)
open WorkStack (Actor)
open Component (Open Commutes history mapState)

abbrev Offered (c : Context) := Attempt c.guest × Controls

def guards (c : Context) (s : Ledger) (a : Attempt c.guest) : Controls :=
  controls c.program c.guest s c.feeLimit a.preparation (envelopeAt c s a)

/-- Project the ideal receipt to the release-facing main/reverted/rejected
receipt. Both native collection and signer-only collection emit zero events. -/
def machine (c : Context) : Open (Offered c) PreparedLedger.Receipt Empty (Nat → Nat) := fun s (a,ctl) =>
  (Ideal.wireMachine FlatRefinement.side (fun actor => FlatRefinement.program (ReplaySettlement.erase c.guest) actor.val)
    encoding explain Fault.charged (events c.program c.guest) s
      ⟨FlatRefinement.ports a.preparation.word,ctl⟩).map (Except.map observe)

/-- Both sides agree on every public address, the full common receipt and
definedness. The release and ideal state spaces are different. -/
theorem step_eq (c : Context) (s : Ledger) (a : Attempt c.guest) :
    machine c (view s) (a,guards c s a) = (release c s a).map (mapState view) := by
  simp only [machine,Ideal.wireMachine,release,Part.map_map]
  let env := envelopeAt c s a
  let ctl := guards c s a
  cases gate : env.admission with
  | some e =>
    rw [Component.PublicLedger.denied _ _ _ _ _ _ (show ctl.admission = some e from gate),
      ReplaySettlement.admission_first gate]; rfl
  | none =>
    rw [Component.PublicLedger.admitted _ _ _ _ _ _ (show ctl.admission = none from gate),
      endpoint_eq a.valid]
    simp only [ReplaySettlement.settle, show (envelopeAt c s a).admission = none from gate,Part.map_map]
    congr 1
    funext raw
    exact congrArg (Except.ok (ε := Empty)) (finish_eq c.program c.guest c.root s c.feeLimit a.preparation env raw).symm

/-- The hidden checks belong to the actual head reached by earlier submissions.
A divergent attempt has no successor at which the remaining checks can be demanded. -/
def Aligned (c : Context) : Ledger → List (Offered c) → Prop
  | _, [] => True
  | s, (a,provided) :: rest => provided = guards c s a ∧
      ∀ r t, .ok (r,t) ∈ release c s a → Aligned c t rest

/-- Every finite input sequence admits an aligned control sequence, on arbitrary
release ledgers, including when a prefix diverges. -/
theorem exists_aligned (c : Context) (s : Ledger) (xs : List (Attempt c.guest)) :
    ∃ offered : List (Offered c), offered.map Prod.fst = xs ∧ Aligned c s offered := by
  induction xs generalizing s with
  | nil => exact ⟨[],rfl,trivial⟩
  | cons a rest ih =>
    classical
    by_cases finite : ∃ r t, .ok (r,t) ∈ release c s a
    · obtain ⟨r,t,first⟩ := finite
      obtain ⟨tail,word,aligned⟩ := ih t
      refine ⟨(a,guards c s a) :: tail, by simp [word], rfl,?_⟩
      intro r' t' step
      have same := congrArg Prod.snd (Except.ok.inj (Part.mem_unique step first))
      change t' = t at same
      rw [same]
      exact aligned
    · obtain ⟨tail,word,_⟩ := ih s
      exact ⟨(a,guards c s a) :: tail, by simp [word], rfl,
        fun r t step => False.elim (finite ⟨r,t,step⟩)⟩

theorem history_eq (c : Context) (s : Ledger) (offered : List (Offered c)) (aligned : Aligned c s offered) :
    history (machine c) (view s) offered =
      (history (release c) s (offered.map Prod.fst)).map (mapState view) := by
  induction offered generalizing s with
  | nil => rfl
  | cons arg rest ih =>
    obtain ⟨a,ctl⟩ := arg
    obtain ⟨rfl,follows⟩ := aligned
    apply Part.ext
    intro out
    cases out with
    | error e => exact Empty.elim e
    | ok pair =>
      obtain ⟨rs,v⟩ := pair
      rw [Component.history_cons,Part.mem_map_iff]
      constructor
      · rintro ⟨r,u,tail,first,later,rfl⟩
        rw [step_eq,Part.mem_map_iff] at first
        obtain ⟨ans,actual,eq⟩ := first
        cases ans with
        | error e => exact Empty.elim e
        | ok pair =>
          obtain ⟨o,t⟩ := pair
          cases eq
          rw [ih t (follows o t actual),Part.mem_map_iff] at later
          obtain ⟨answer,ran,same⟩ := later
          cases answer with
          | error e => exact Empty.elim e
          | ok pair =>
            obtain ⟨os,f⟩ := pair
            cases same
            exact ⟨_,Component.history_cons.mpr ⟨_,_,_,actual,ran,rfl⟩,rfl⟩
      · rintro ⟨raw,ran,same⟩
        cases raw with
        | error e => exact Empty.elim e
        | ok pair =>
          obtain ⟨os,f⟩ := pair
          cases same
          obtain ⟨o,t,tail,first,later,rfl⟩ := Component.history_cons.mp ran
          exact ⟨o,view t,tail,by rw [step_eq]; exact Part.mem_map _ first,
            by rw [ih t (follows o t first)]; exact Part.mem_map _ later,rfl⟩

/-- Fixed-input homomorphism when the head-dependent gates descend to the public
view. This hypothesis mentions checks and the preparation, never a receipt, a
public trial result, or any successor. -/
theorem hom_of_guards (c : Context) (policy : (Nat → Nat) → Attempt c.guest → Controls)
    (descends : ∀ s a, policy (view s) a = guards c s a) :
    Commutes view (release c) (fun s a => machine c s (a,policy s a)) := by
  intro s a
  change machine c (view s) (a,policy (view s) a) = _
  rw [descends]
  exact step_eq c s a

end LEE.V041.PublicLedgerBridge
