import ReplaySettlement

/-! Exact receipts after a finite replay error. A private fee output is an admitted proof
field; the native public credit still executes against the original validation head. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement
open SettlementAtomicity hiding settle
open LEE.Settlement (Outcome)
open WorkStack (Call Token)

/-- Decode only private-to-public native credits in their original wire order. The
admitted native amount decoder identifies this canonical payload and target program. -/
def credits (decodeAmount : Call → Option Nat) (w : List Token) : List Credit := w.filterMap fun
  | .toPublic d => do
    let some (.hidden sender) := d.sender | none
    let amount ← decodeAmount d
    return ⟨sender,d.receiver,amount⟩
  | _ => none

private theorem result_iff {program g root pre live feeLimit p env run out}
    (admit : env.admission = none)
    (executed : run ∈ Tagged.publicRun (erase g) (publicSide pre) p.word) :
    out ∈ settle program g root pre live feeLimit p env ↔
      finish program g root pre live feeLimit (transaction program g p env) run = out := by
  have hit := of_run (program := program) (root := root) (live := live)
    (feeLimit := feeLimit) admit executed
  exact ⟨fun ok => Part.mem_unique hit ok,fun eq => eq ▸ hit⟩

theorem external_error_iff {program g root pre live feeLimit p env err out}
    (admit : env.admission = none)
    (executed : .error err ∈ Tagged.publicRun (erase g) (publicSide pre) p.word)
    (charge : (fault err).charged = true) (externalFee : env.externalFee = true)
    (noFeeProof : env.fallback = none) :
    out ∈ settle program g root pre live feeLimit p env ↔
      Application root live (.reverted (fault err) {signers := env.signers}) out := by
  rw [result_iff admit executed]
  unfold finish
  rw [show trialResult program g pre (transaction program g p env) (.error err) = .error (fault err) by rfl,
      selectTrial_external charge externalFee noFeeProof, application_iff]
  rfl

def feeDiff (pre : Ledger) (env : Envelope) (fb : Fallback) : Diff :=
  ⟨env.signers,creditWrites pre fb.crossing,[fb.commitment],[fb.spend],[],[],
   payerBindings env.bindings fb.crossing⟩

theorem native_error_iff {program g root pre live feeLimit p env err out fb}
    (admit : env.admission = none)
    (executed : .error err ∈ Tagged.publicRun (erase g) (publicSide pre) p.word)
    (charge : (fault err).charged = true) (fee : env.fallback = some fb)
    (fresh : fb.commitment ∉ pre.registered)
    (fits : (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ feeLimit) :
    out ∈ settle program g root pre live feeLimit p env ↔
      Application root live (.reverted (fault err) (feeDiff pre env fb)) out := by
  let st : Stage := {writes := [(fb.crossing.recipient,creditedAccount pre fb.crossing)]}
  have trial : fallbackTrial pre (nativeCredit feeLimit) (transaction program g p env) fb = .ok st := by
    simp only [fallbackTrial,if_neg fresh]
    unfold SettlementAtomicity.trial nativeCredit nativeRecipient at *
    simp [execute,st,creditedAccount,nativeRecipient,fits]
    rfl
  rw [result_iff admit executed]
  unfold finish
  rw [show trialResult program g pre (transaction program g p env) (.error err) = .error (fault err) by rfl,
      selectTrial_fallback charge fee trial, application_iff]
  rfl

theorem fallback_failure {program g root pre live feeLimit p env err fb reason}
    (admit : env.admission = none)
    (executed : .error err ∈ Tagged.publicRun (erase g) (publicSide pre) p.word)
    (charge : (fault err).charged = true) (fee : env.fallback = some fb)
    (failed : fallbackTrial pre (nativeCredit feeLimit) (transaction program g p env) fb = .error reason) :
    .rejected reason ∈ settle program g root pre live feeLimit p env := by
  apply (result_iff admit executed).mpr
  unfold finish
  rw [show trialResult program g pre (transaction program g p env) (.error err) = .error (fault err) by rfl,
    selectTrial_failed_fallback charge fee failed]
  rfl

/-- The fallback's own validation failure overrides the chargeable main error even if
there is also an external signer. No invocation result or hand-written fault is an input. -/
theorem native_overflow {program g root pre live feeLimit p env err fb}
    (admit : env.admission = none)
    (executed : .error err ∈ Tagged.publicRun (erase g) (publicSide pre) p.word)
    (charge : (fault err).charged = true) (fee : env.fallback = some fb)
    (fresh : fb.commitment ∉ pre.registered)
    (overflow : feeLimit < (nativeRecipient pre fb.crossing).data + fb.crossing.amount) :
    .rejected .creditOverflow ∈ settle program g root pre live feeLimit p env := by
  apply fallback_failure admit executed charge fee
  unfold nativeRecipient at overflow
  simp [fallbackTrial,fresh,trial,nativeCredit,execute,Nat.not_le.mpr overflow]

theorem stale_fallback {program g root pre live feeLimit p env err fb}
    (admit : env.admission = none)
    (executed : .error err ∈ Tagged.publicRun (erase g) (publicSide pre) p.word)
    (charge : (fault err).charged = true) (fee : env.fallback = some fb)
    (stale : fb.commitment ∈ pre.registered) :
    .rejected .staleCommitment ∈ settle program g root pre live feeLimit p env := by
  exact fallback_failure admit executed charge fee (by simp [fallbackTrial,stale])

end LEE.V041.ReplaySettlement
