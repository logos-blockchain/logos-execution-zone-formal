import PublicLedgerHistory
import PaymentHistory

/-! The funded common recipient is read and written through the arbitrary-history
bridge. Suppressing the public data writes contradicts its first balance. -/
set_option autoImplicit false
namespace LEE.V041.PublicLedgerBridge
open PaymentHistory (Book Payer context input ledger genesis recipient)
open PreparedLedger (release)
open Component (history mapState)

private def offer (b : Book) (i : Payer) : Offered context := (input i,guards context (ledger b) (input i))

private theorem ideal_payment {b : Book} {i : Payer} {r t}
    (actual : .ok (r,t) ∈ PaymentHistory.release (ledger b) i) :
    .ok (r,view t) ∈ machine context (view (ledger b)) (offer b i) := by
  rw [show machine context (view (ledger b)) (offer b i) = _ from step_eq context (ledger b) (input i)]
  exact Part.mem_map _ actual

/-- Exact receipts and durable public states along the independently driven
three-unit and four-unit actions, followed by a byte-identical stale retry. -/
theorem funded_history :
    view genesis recipient = 10 ∧ view (ledger (.one .first)) recipient = 13 ∧
    view (ledger (.both .first)) recipient = 17 ∧
    .ok ([.main [],.main [],.rejected .staleCommitment],view (ledger (.both .first))) ∈
      history (machine context) (view genesis)
        [offer .fresh .first,offer (.one .first) .second,offer (.both .first) .first] := by
  obtain ⟨_,_,first,one,second,both,_,_,_,_,_,_,retry⟩ := PaymentHistory.three_then_four
  refine ⟨rfl,one,both,Component.history_cons.mpr ⟨_,_,_,ideal_payment (b := .fresh) first,?_,rfl⟩⟩
  refine Component.history_cons.mpr ⟨_,_,_,ideal_payment (b := .one .first) second,?_,rfl⟩
  exact Component.history_cons.mpr ⟨_,_,[],ideal_payment (b := .both .first) retry,Part.mem_some _,rfl⟩

/-- Any alternative release implementation that acknowledges the first payment
while leaving its recipient at ten violates the general one-step equality. Its other
cells, validation machinery, private notes and spend tags can be arbitrary. -/
theorem unchanged_recipient_breaks_refinement
    (alternative : Component.Open (PreparedLedger.Attempt context.guest) PreparedLedger.Receipt Empty SettlementAtomicity.Ledger)
    {final} (ran : .ok (.main [],final) ∈ alternative genesis (input .first))
    (unchanged : view final recipient = view genesis recipient) :
    machine context (view genesis) (offer .fresh .first) ≠
      (alternative genesis (input .first)).map (mapState view) := by
  intro same
  have pay := ideal_payment (b := .fresh) PaymentHistory.three_then_four.2.2.1
  change .ok (.main [],view (ledger (.one .first))) ∈ machine context (view genesis) (offer .fresh .first) at pay
  rw [same] at pay
  have bad : .ok (.main [],view final) ∈ (alternative genesis (input .first)).map (mapState view) :=
    Part.mem_map _ ran
  have eq := congrArg (fun pair : PreparedLedger.Receipt × (Nat → Nat) => pair.2 recipient)
    (Except.ok.inj (Part.mem_unique bad pay))
  change view final recipient = 13 at eq
  change view final recipient = 10 at unchanged
  omega

end LEE.V041.PublicLedgerBridge
