import SettlementSpend

/-! A proof-funded fallback opens the payer's actual prior leaf. The main
journal also names an unrelated spend. A second application of the validated
transaction reaches the later head and fails its nullifier check. -/
set_option autoImplicit false
namespace LEE.V041.SettlementSpend.Examples
open SpendBinding SettlementAtomicity

private def payerVersion : Account := ⟨2,[7]⟩
private def leaf := Commitment.account 4 payerVersion
private def payerInput : Action Digest := .account (.update 4 payerVersion 0 [])

private def nullifier : Preimage → Nat
  | .update (.account owner _) _ => owner
  | _ => 0

/-- Numerical handles for the example's initial root and its successor. -/
private def rootId (d : Digest) := if d = .leaf leaf then 11 else 12
private def rootOf (xs : List Commitment) := if xs.length = 1 then 11 else 12
private def pre : Ledger := {leaves := [leaf],registered := [leaf],roots := [11]}
private def tx : Tx :=
  withPayer {main := [⟨5,fun _ => .error (.chargeable 2)⟩]} [] [(9,11)]
    ⟨4,(4,11),3,7,[]⟩ (fun n rest => n.toUInt8 :: rest) 5 1 [⟨8,5,1⟩]
private def selected := select pre (nativeCredit 20) tx
private def out := settle rootOf pre pre (nativeCredit 20) tx
private def paid := durable pre out

private theorem opens_payer : OpensRow symbolic id nullifier rootId pre.leaves payerInput (4,11) := by
  refine ⟨.leaf leaf,rfl,?_,rfl⟩
  exact ⟨[leaf],[],0,rfl,by decide,rfl⟩

/-- The same prepared input is applied on two different live heads. The trace
contains only the first payer opening. The second receipt preserves its head,
and the main-only nullifier 9 is still available. -/
theorem fallback_then_retry :
    Trace symbolic id nullifier rootId rootOf pre [selected,selected] [payerInput] paid ∧
    paid.spent = [4] ∧ 9 ∉ paid.spent ∧
    settle rootOf pre paid (nativeCredit 20) tx = .rejected (.spentNullifier 4) := by
  have firstEvidence : Witnesses symbolic id nullifier rootId pre selected out [payerInput] :=
    ⟨_,rfl,.cons opens_payer .nil⟩
  have first := (Trace.initial (h := symbolic) (keys := id) (hash := nullifier)
    (rootId := rootId) (rootOf := rootOf) (start := pre)).record_settlement
    pre (nativeCredit 20) tx firstEvidence
  have again := first.record_settlement (now := []) pre (nativeCredit 20) tx (by rfl)
  exact ⟨again,rfl,by decide,rfl⟩

end LEE.V041.SettlementSpend.Examples
