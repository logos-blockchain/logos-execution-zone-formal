import MixedNative

/-! Exact selection and application for the mixed two-claim native program.
The public business recipient can overflow, even if the fee inbox still fits.
An independently overflowing fee inbox also fails fee-only replay. -/
set_option autoImplicit false
namespace LEE.V041.MixedNative
open SpendBinding (Commitment)
open SettlementAtomicity (Applied Diff Credit Fault creditedAccount creditWrites nativeRecipient netWrites)
open NativeCreditWire (limit)
abbrev Head := SettlementAtomicity.Ledger

/-- Replaying a promoted well-typed credit has exactly the result of
decoding its canonical body and running the native actor with no grants.
The only failing case for these bytes is checked addition overflow. -/
theorem replay_native_body (src dst : Nat) (n : NativeCreditWire.Amount) :
    SettlementAtomicity.nativeCredit limit ⟨src,dst,n.val⟩ =
      [⟨dst,fun a => match NativeCreditWire.receive dst (NativeCreditWire.body src dst n.val) a.data with
        | none => .error .creditOverflow
        | some balance => .ok {data := balance}⟩] := by
  unfold SettlementAtomicity.nativeCredit
  congr 2
  funext a
  rw [NativeCreditWire.receive_body]
  split <;> rfl

def fits (s : Head) (c : Credit) := (nativeRecipient s c).data+c.amount ≤ limit
instance (s : Head) (c : Credit) : Decidable (fits s c) := inferInstanceAs (Decidable (_ ≤ _))

def publicStage (s : Head) (p : Prepared) : SettlementAtomicity.Stage :=
  {writes := [(p.st.fee.recipient,creditedAccount s p.st.fee),
              (p.st.business.recipient,creditedAccount s p.st.business)]}

def mainDiff (s : Head) (rank : Commitment → Nat) (p : Prepared) : Diff :=
  {writes := netWrites s (publicStage s p).writes, spends := p.rows, notes := p.notes rank}

def fallbackDiff (s : Head) (p : Prepared) : Diff :=
  {writes := creditWrites s p.st.fee, spends := [p.payerRow],
   notes := [p.successor (p.st.predecessor-p.st.fee.amount)]}

def run (rootOf : List Commitment → Nat) (pre live : Head) (rank : Commitment → Nat) (p : Prepared) :=
  SettlementAtomicity.settle rootOf pre live (SettlementAtomicity.nativeCredit limit) (transaction pre rank p)

theorem main_trial_eq (s : Head) (rank : Commitment → Nat) (p : Prepared)
    (distinct : p.st.fee.recipient ≠ p.st.business.recipient) :
    SettlementAtomicity.mainTrial s (transaction s rank p) =
      if fits s p.st.business ∧ fits s p.st.fee then .ok (publicStage s p) else .error .creditOverflow := by
  by_cases b : fits s p.st.business <;> by_cases f : fits s p.st.fee <;>
    unfold fits nativeRecipient at b f <;>
    simp [SettlementAtomicity.mainTrial,transaction,SettlementAtomicity.trial,SettlementAtomicity.execute,
      SettlementAtomicity.nativeCredit,fits,publicStage,creditedAccount,nativeRecipient,List.lookup,
      beq_eq_false_iff_ne.mpr distinct,SettlementAtomicity.unsupported,SettlementAtomicity.unboundAddress,b,f]

theorem accepted_main_iff {rootOf pre live rank p f events}
    (distinct : p.st.fee.recipient ≠ p.st.business.recipient) :
    run rootOf pre live rank p = .main (f,events) ↔
    admission pre rank p = none ∧ fits pre p.st.business ∧ fits pre p.st.fee ∧
      Applied rootOf live (mainDiff pre rank p) f events := by
  unfold run
  rw [SettlementAtomicity.settle_iff]
  constructor
  · rintro ⟨_,chosen,applied⟩
    cases applied with
    | main facts =>
      cases chosen with
      | main start ran =>
        rw [main_trial_eq _ _ _ distinct] at ran
        split at ran <;> try contradiction
        rename_i supported
        cases ran
        exact ⟨start,supported.1,supported.2,by simpa [transaction,mainDiff,publicStage] using facts⟩
  · rintro ⟨start,b,f,done⟩
    have ran := main_trial_eq pre rank p distinct
    rw [if_pos ⟨b,f⟩] at ran
    exact ⟨_,.main start ran,.main (by simpa [transaction,mainDiff,publicStage] using done)⟩

private theorem fallback_trial_eq (s : Head) (rank : Commitment → Nat) (p : Prepared) :
    let fb : SettlementAtomicity.Fallback :=
      ⟨p.payerRow,p.successor (p.st.predecessor-p.st.fee.amount),p.st.fee⟩
    SettlementAtomicity.fallbackTrial s (SettlementAtomicity.nativeCredit limit) (transaction s rank p) fb =
      if fb.commitment ∈ s.registered then .error .staleCommitment else
        if fits s p.st.fee then .ok {writes := [(p.st.fee.recipient,creditedAccount s p.st.fee)]}
        else .error .creditOverflow := by
  dsimp only
  by_cases fit : fits s p.st.fee <;> unfold fits nativeRecipient at fit <;>
    simp [SettlementAtomicity.fallbackTrial,SettlementAtomicity.trial,SettlementAtomicity.execute,
      SettlementAtomicity.nativeCredit,SettlementAtomicity.unsupported,SettlementAtomicity.unboundAddress,
      creditedAccount,nativeRecipient,fits,fit]

/-- For an applied charged revert, business overflow follows from actual
public replay. The fee itself must fit the original payer and the live inbox.
The fallback selects neither claimed message spend nor either dummy leaf. -/
theorem accepted_fallback_iff {rootOf pre live rank p f events cause}
    (distinct : p.st.fee.recipient ≠ p.st.business.recipient) :
    run rootOf pre live rank p = .reverted cause (f,events) ↔
    admission pre rank p = none ∧ cause = .creditOverflow ∧ ¬ fits pre p.st.business ∧
      p.st.fee.amount ≤ p.st.predecessor ∧ p.successor (p.st.predecessor-p.st.fee.amount) ∉ pre.registered ∧
      fits pre p.st.fee ∧ Applied rootOf live (fallbackDiff pre p) f events := by
  unfold run
  rw [SettlementAtomicity.settle_iff]
  constructor
  · rintro ⟨_,chosen,applied⟩
    cases applied with
    | reverted facts =>
      cases chosen with
      | external _ _ _ _ e => contradiction
      | fallback start main _ hasFB replay =>
        change p.fallback = _ at hasFB
        rw [fallback_eq] at hasFB
        split at hasFB <;> try contradiction
        rename_i funded
        cases hasFB
        rw [fallback_trial_eq] at replay
        split at replay <;> try contradiction
        rename_i fresh
        split at replay <;> try contradiction
        rename_i inbox
        cases replay
        rw [main_trial_eq _ _ _ distinct] at main
        split at main <;> try contradiction
        rename_i failed
        cases main
        exact ⟨start,rfl,fun fit => failed ⟨fit,inbox⟩,Nat.le_of_not_lt funded,fresh,inbox,
          by simpa [fallbackDiff,transaction,creditWrites,netWrites,SettlementAtomicity.payerBindings] using facts⟩
  · rintro ⟨start,rfl,failed,funded,fresh,inbox,done⟩
    have main := main_trial_eq pre rank p distinct
    rw [if_neg (fun fits => failed fits.1)] at main
    have fb := fallback_eq p
    rw [if_neg (Nat.not_lt_of_ge funded)] at fb
    have replay := fallback_trial_eq pre rank p
    simp only [if_neg fresh,if_pos inbox] at replay
    exact ⟨_,.fallback start main rfl fb replay,.reverted
      (by simpa [fallbackDiff,transaction,creditWrites,netWrites,SettlementAtomicity.payerBindings] using done)⟩

theorem selected_main {rootOf pre live rank p f events}
    (distinct : p.st.fee.recipient ≠ p.st.business.recipient)
    (ok : run rootOf pre live rank p = .main (f,events)) :
    SettlementAtomicity.select pre (SettlementAtomicity.nativeCredit limit) (transaction pre rank p) =
      .main (mainDiff pre rank p) := by
  obtain ⟨start,b,fee,_⟩ := (accepted_main_iff distinct).mp ok
  have trial := main_trial_eq pre rank p distinct
  rw [if_pos ⟨b,fee⟩] at trial
  apply SettlementAtomicity.select_iff.mpr
  simpa [mainDiff,transaction,publicStage] using
    (SettlementAtomicity.Selection.main (replay := SettlementAtomicity.nativeCredit limit) start trial)

theorem selected_fallback {rootOf pre live rank p f events cause}
    (distinct : p.st.fee.recipient ≠ p.st.business.recipient)
    (ok : run rootOf pre live rank p = .reverted cause (f,events)) :
    SettlementAtomicity.select pre (SettlementAtomicity.nativeCredit limit) (transaction pre rank p) =
      .reverted cause (fallbackDiff pre p) := by
  obtain ⟨start,rfl,failed,funded,fresh,inbox,_⟩ := (accepted_fallback_iff distinct).mp ok
  have main := main_trial_eq pre rank p distinct
  rw [if_neg (fun fits => failed fits.1)] at main
  have fb := fallback_eq p
  rw [if_neg (Nat.not_lt_of_ge funded)] at fb
  have replay := fallback_trial_eq pre rank p
  simp only [if_neg fresh,if_pos inbox] at replay
  apply SettlementAtomicity.select_iff.mpr
  simpa [fallbackDiff,transaction,creditWrites,netWrites,SettlementAtomicity.payerBindings] using
    (SettlementAtomicity.Selection.fallback start main rfl fb replay)

theorem Prepared.rows_perm (p : Prepared) : p.rows.Perm [p.payerRow,p.firstRow,p.secondRow] :=
  List.perm_insertionSort _ _

theorem Prepared.notes_perm (p : Prepared) (rank : Commitment → Nat) :
    (p.notes rank).Perm [p.successor p.st.afterFee,.dummy p.firstFiller,.dummy p.secondFiller] :=
  List.perm_insertionSort _ _

theorem prepare_rows {D} {h : SpendBinding.Hashing D} {keys hash rootId dummyId w t p}
    (ok : prepare h keys hash rootId dummyId w t = some p) :
    p.owner = w.receiver.owner ∧ p.nextNonce = w.nextNonce ∧ privateRun w t = some p.st ∧
    row h keys hash rootId (.account w.receiver) = some p.payerRow ∧
    row h keys hash rootId w.first.action = some p.firstRow ∧
    row h keys hash rootId w.second.action = some p.secondRow := by
  obtain ⟨st,x,y,z,run,px,fy,sz,rfl⟩ := prepare_iff.mp ok
  exact ⟨rfl,rfl,run,px,fy,sz⟩

end LEE.V041.MixedNative
