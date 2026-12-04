import PreparedLedger
import ReplaySettlementFees
import NativeLedgerBalance

/-! Data at every public address after an applied release diff, at a common
validation and application head. The fee credit starts at the original balance. -/
set_option autoImplicit false
namespace LEE.V041.PublicLedgerBridge
open SettlementAtomicity
open ReplaySettlement (Entry Envelope)
open SettlementNativeFee (balance_after publicBalance)

def view (s : Ledger) : Nat → Nat := (ReplaySettlement.publicSide s).state

def target (e : Entry) := e.1.receiver

private theorem lookup_log (xs : List Entry) (value : Nat → PublicAccount) (a : Nat) :
    (xs.map fun e => (target e,value (target e))).lookup a =
      if a ∈ xs.map target then some (value a) else none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : a = target x
    · subst a; simp [List.lookup]
    · have mem : (a ∈ (x :: xs).map target) ↔ a ∈ xs.map target := by
        simp only [List.map_cons,List.mem_cons,eq,false_or]
      simp only [propext mem]
      simp [List.lookup,eq,ih,beq_eq_false_iff_ne.mpr eq]

/-- A repeated public activation still has just one final data value. An omitted
net write and a signer rotation preserve the old value at that address. -/
theorem main_data {program g head tx pub root f xs}
    (applied : Applied root head (mainDiff head tx (ReplaySettlement.stage program g head pub)) f xs) :
    view f = fun a => if a ∈ pub.inputs.map target then pub.state a else view head a := by
  funext a
  let value (n : Nat) : PublicAccount := {(head.accounts n).getD {} with data := pub.state n}
  have found := lookup_log pub.inputs.reverse value a
  simp only [List.map_reverse,List.mem_reverse] at found
  have balance := balance_after applied a
  change view f a = ((((netWrites head (ReplaySettlement.stage program g head pub).writes).lookup a).orElse
    (fun _ => head.accounts a)).getD {}).data at balance
  rw [balance,netWrites_lookup]
  change ((match (pub.inputs.reverse.map (fun e => (target e,value (target e)))).lookup a with
      | none => none
      | some v => if head.accounts a = some v then none else some v).orElse
      (fun _ => head.accounts a) |>.getD {}).data = _
  rw [show (pub.inputs.reverse.map (fun e => (target e,value (target e)))).lookup a =
    if a ∈ pub.inputs.map target then some (value a) else none by simpa only [List.map_reverse] using found]
  by_cases active : a ∈ pub.inputs.map target
  · simp only [if_pos active]
    by_cases same : head.accounts a = some (value a)
    · simp only [if_pos same,Option.orElse_none]
      rw [same]; rfl
    · simp [same,value]
  · simp [active,view,ReplaySettlement.publicSide]

theorem external_data {root head signers f xs}
    (applied : Applied root head {signers := signers} f xs) : view f = view head := by
  funext a
  exact balance_after applied a

theorem fee_data {root head env fb f xs}
    (applied : Applied root head (ReplaySettlement.feeDiff head env fb) f xs) :
    view f = Function.update (view head) fb.crossing.recipient
      (view head fb.crossing.recipient + fb.crossing.amount) := by
  funext a
  have same := balance_after applied a
  change view f a = ((((creditWrites head fb.crossing).lookup a).orElse
    (fun _ => head.accounts a)).getD {}).data at same
  rw [same]
  by_cases eq : a = fb.crossing.recipient
  · subst a
    rw [Function.update_self]
    unfold creditWrites
    split
    · rename_i unchanged
      simp only [List.lookup_nil,Option.orElse_none]
      change ((head.accounts _).getD {}).data = (creditedAccount head fb.crossing).data
      rw [unchanged]; rfl
    · simp [creditedAccount,nativeRecipient,view,ReplaySettlement.publicSide]
  · rw [Function.update_of_ne eq]
    unfold creditWrites
    split <;> simp [List.lookup,eq,view,ReplaySettlement.publicSide,beq_eq_false_iff_ne.mpr eq]

end LEE.V041.PublicLedgerBridge
