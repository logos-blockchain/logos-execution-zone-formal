import ResourceLedgerHistory
import PaymentHistory
import PublicLedgerObservability

/-! Fixed-input histories on the resource ledger with live journal admission. -/
set_option autoImplicit false
namespace LEE.V041.ResourceLedgerExamples
open LEE.Component (history history_cons mapState)
open ResourceLedgerBridge (State view ideal SameAdmission journalAdmission journalAdmission_eq)
open PaymentHistory (context input genesis ledger recipient note initialLeaves nullifier)

theorem payment_admission : SameAdmission context journalAdmission :=
  fun s a => journalAdmission_eq s a.preparation a.envelope

/-- All finite lists of valid private-root preparations for this native guest, from any head.
The ideal runs admission on its own evolving resources before each attempt. -/
theorem payment_history (s : SettlementAtomicity.Ledger) (xs : List (PreparedLedger.Attempt context.guest)) :
    history (ideal context journalAdmission) (view s) xs =
      (history (PreparedLedger.release context) s xs).map (mapState view) :=
  ResourceLedgerBridge.history_agreement context journalAdmission payment_admission s xs

private theorem moves {c : PreparedLedger.Context} (admit : SameAdmission c journalAdmission)
    {s a r t} (one : .ok (r,t) ∈ PreparedLedger.release c s a) :
    .ok (r,view t) ∈ ideal c journalAdmission (view s) a := by
  rw [ResourceLedgerBridge.ledger_commutes c journalAdmission admit s a]
  exact Part.mem_map (mapState view) one

/-- Two transfers prepared against the ten-unit genesis head settle consecutively. Repeating
the first input at seventeen returns the stale-successor error and preserves every resource. -/
theorem credits_and_retry :
    let run := ideal context journalAdmission
    let one := view (ledger (.one .first))
    let both := view (ledger (.both .first))
    (view genesis).data recipient = 10 ∧
    .ok (.main [],one) ∈ run (view genesis) (input .first) ∧ one.data recipient = 13 ∧
    .ok (.main [],both) ∈ run one (input .second) ∧ both.data recipient = 17 ∧
    .ok (.rejected .staleCommitment,both) ∈ run both (input .first) ∧
    .ok ([.main [],.main [],.rejected .staleCommitment],both) ∈
      history run (view genesis) [input .first,input .second,input .first] ∧
    both.leaves = initialLeaves ++ [note .first,note .second] ∧
    both.registered = [note .second,note .first] ++ initialLeaves ∧
    both.spent = [nullifier .second,nullifier .first] ∧
    both.roots = [44,42,41] ∧ both.bindings = (view genesis).bindings := by
  obtain ⟨_,_,first,at13,second,at17,_,_,_,_,leaves,spent,retry⟩ := PaymentHistory.three_then_four
  have a := moves payment_admission first
  have b := moves payment_admission second
  have r := moves payment_admission retry
  refine ⟨rfl,a,at13,b,at17,r,?_,leaves,rfl,spent,rfl,rfl⟩
  exact history_cons.mpr ⟨_,_,_,a,history_cons.mpr ⟨_,_,_,b,
    history_cons.mpr ⟨_,_,_,r,Part.mem_some _,rfl⟩,rfl⟩,rfl⟩

/-- Two heads present identical public cells to the same second counter update. Its own
successor is fresh at both heads. The earlier private update spent its predecessor only
at the second head, so the resource machine preserves both distinct release decisions. -/
theorem private_counter :
    let c := PublicLedgerObservability.context
    let next := PublicLedgerObservability.afterOne
    let upd := PublicLedgerObservability.input
    let run := ideal c journalAdmission
    (view genesis).data = (view next).data ∧
    (view genesis).spent = [] ∧ (view next).spent = [nullifier .first] ∧
    .ok (.main [],view next) ∈ run (view genesis) (upd 1) ∧
    (∃ state, .ok (.main [],state) ∈ run (view genesis) (upd 2)) ∧
    .ok (.rejected (.spentNullifier (nullifier .first)),view next) ∈ run (view next) (upd 2) := by
  have admit : SameAdmission PublicLedgerObservability.context journalAdmission :=
    fun s a => journalAdmission_eq s a.preparation a.envelope
  obtain ⟨_,_,_,_,same,first,⟨next,other⟩,conflict⟩ :=
    PublicLedgerObservability.private_updates_change_admission
  exact ⟨same,rfl,rfl,moves admit first,⟨view next,moves admit other⟩,moves admit conflict⟩

end LEE.V041.ResourceLedgerExamples
