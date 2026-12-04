import PaymentHistory
import PreparedLedgerSpend

/-! Open the actual selected spend rows of either funded account update, across
arbitrarily many submissions in either order at the reachable payment heads. -/
set_option autoImplicit false
namespace LEE.V041.PaymentHistory
open SpendBinding (Action Digest symbolic)
open PreparedLedger (Decision SoundOpenings record)
open SettlementSpend (Opens Witnesses)
open SettlementAtomicity (Application)

def payerKey (a : Nat) : Nat :=
  if a = owner .first then key .first else if a = owner .second then key .second else 0

/-- Use the same predecessor, slot and sibling supplied to the prepared account update. -/
def accountAction (i : Payer) : Action Digest :=
  let w := opening i
  .account (.update (owner i) w.previous w.position w.siblings)

theorem opens_envelope (b : Book) (i : Payer) :
    Opens symbolic payerKey hash rootId (ledger b).leaves [accountAction i] (envelope i).spends := by
  refine .cons ⟨digest initialLeaves, ?_, ?_, ?_⟩ .nil
  · cases i <;> rfl
  · refine ⟨initialLeaves,b.paid.map note,1,?_,by decide,rfl⟩
    cases b with
    | fresh => rfl
    | one a | both a => cases a <;> rfl
  · cases i <;> rfl

/-- Each recognized payment supplies its predecessor opening on a main receipt.
Repeated submissions rejected at admission contribute no opening. -/
def selectedActions : PreparedLedger.OpenRows context Digest := fun _ a receipt =>
  match receipt with
  | .main _ =>
      if a.preparation.receiver = owner .first then [accountAction .first]
      else if a.preparation.receiver = owner .second then [accountAction .second] else []
  | _ => []

private theorem selected_main (i : Payer) (s : Ledger) (xs : List Nat) :
    selectedActions s (input i) (.main xs) = [accountAction i] := by cases i <;> rfl

theorem witnesses_of_payment {b : Book} {i : Payer} {chosen out}
    (picked : Decision context (ledger b) (input i) chosen)
    (applied : Application context.root (ledger b) chosen out) :
    Witnesses symbolic payerKey hash rootId (ledger b) chosen out
      (selectedActions (ledger b) (input i) (record (ledger b) out).1) := by
  cases picked with
  | denied gate => cases applied; rfl
  | @executed raw chosen gate attempt pick =>
    let tx := ReplaySettlement.transaction context.program context.guest (preparation i)
      (PreparedLedger.envelopeAt context (ledger b) (input i))
    change PreparedLedger.preparedChoice _ _ tx (ReplaySettlement.trialResult _ _ _ tx raw) = chosen at pick
    cases result : ReplaySettlement.trialResult context.program context.guest (ledger b) tx raw with
    | error e =>
      rw [result] at pick
      change (.rejected e : LEE.Settlement.Outcome _ _) = chosen at pick
      subst chosen
      cases applied
      rfl
    | ok stage =>
      rw [result] at pick
      change (.main (SettlementAtomicity.mainDiff (ledger b) tx stage)) = chosen at pick
      subst chosen
      cases applied with
      | main ok =>
        refine ⟨_,rfl,?_⟩
        change Opens _ _ _ _ _ (selectedActions _ (input i) (.main _)) (envelope i).spends
        rw [selected_main]
        exact opens_envelope b i
      | mainRejected bad => rfl

/-- The generic object-safety premise is inhabited for every finite list of these
funded attempts, including arbitrary stale retries from any reachable head. -/
theorem sound_openings (b : Book) (xs : List Payer) :
    SoundOpenings context symbolic payerKey hash rootId selectedActions (ledger b) (xs.map input) := by
  induction xs generalizing b with
  | nil => trivial
  | cons i rest ih =>
    intro chosen out picked applied
    refine ⟨witnesses_of_payment picked applied,?_⟩
    have actual : .ok (record (ledger b) out) ∈ release (ledger b) i :=
      Part.mem_map _ (PreparedLedger.atomic_iff.mp ⟨chosen,picked,applied⟩)
    rw [release_refines b i] at actual
    have equal := Part.mem_some_iff.mp actual
    have next := congrArg Prod.snd (Except.ok.inj equal)
    change (record (ledger b) out).2 = ledger (decidePayment b i).2 at next
    rw [next]
    exact ih _

/-- Selected predecessor account versions occur at most once in the actual
receipt-ordered reports. This uses the symbolic Merkle tree and both fixed keys. -/
theorem selected_resources_once {b : Book} {xs : List Payer} {reports final}
    (ran : .ok (reports,final) ∈ Component.history (PreparedLedger.withOpenings context selectedActions)
      (ledger b) (xs.map input)) :
    ((reports.flatMap Prod.snd).filterMap Action.resource).Nodup :=
  PreparedLedger.symbolic_spent_object_once (sound_openings b xs) ran

private theorem opened_step (b : Book) (i : Payer) :
    let (receipt,next) := decidePayment b i
    .ok ((receipt,selectedActions (ledger b) (input i) receipt),ledger next) ∈
      PreparedLedger.withOpenings context selectedActions (ledger b) (input i) := by
  have follows : .ok ((decidePayment b i).1,ledger (decidePayment b i).2) ∈ release (ledger b) i := by
    rw [release_refines b i]
    exact Part.mem_some _
  exact Part.mem_map _ follows

/-- The three-unit payment and the four-unit payment open their respective
regular versions. The stale resubmission opens nothing and leaves the ledger alone. -/
theorem three_four_retry_openings :
    .ok ([(.main [],[accountAction .first]),(.main [],[accountAction .second]),
          (.rejected .staleCommitment,[])],ledger (.both .first)) ∈
      Component.history (PreparedLedger.withOpenings context selectedActions) genesis
        [input .first,input .second,input .first] := by
  refine Component.history_cons.mpr ⟨_,_,_,opened_step .fresh .first,?_,rfl⟩
  refine Component.history_cons.mpr ⟨_,_,_,opened_step (.one .first) .second,?_,rfl⟩
  exact Component.history_cons.mpr ⟨_,_,[],opened_step (.both .first) .first,Part.mem_some _,rfl⟩

end LEE.V041.PaymentHistory
