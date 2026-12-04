import SignedLedger
import ReplaySettlementThreshold

/-! The threshold attempt at head ten, with its external signer 21 presented as a claim. -/
set_option autoImplicit false
namespace LEE.V041.SignedLedger.Examples
open ReplaySettlement.Threshold
open PreparedLedger (Context Attempt)

def context : Context := {guest, program := ReplaySettlement.idOf, root, feeLimit := 100}

def attempt : Attempt context.guest := ⟨frozen,prepared_at_two.1,envelope⟩

def claims : List Claim := [⟨21,0,0,8⟩]

/-- The external signer pays for the revert at ten and advances once. The identical
signed attempt is then refused with no effect. -/
theorem paid_once :
    ∃ t, .ok (.reverted (.crossMessageMismatch 1) [],t) ∈ release context (head 10) (claims,attempt) ∧
      t.accounts 21 = some {nonce := 1,key := 8} ∧
      release context t (claims,attempt) = Part.some (.ok (.rejected (.structural 1),t)) :=
  ⟨_,Part.mem_map _ (ReplaySettlement.of_run
    (env := PreparedLedger.envelopeAt context (head 10) (sign attempt claims)) rfl at_ten),rfl,rfl⟩

theorem stale_nonce :
    release context (head 10) ([⟨21,1,0,8⟩],attempt) = Part.some (.ok (.rejected (.structural 1),head 10)) :=
  rfl

theorem wrong_key :
    release context (head 10) ([⟨21,0,5,8⟩],attempt) = Part.some (.ok (.rejected (.structural 1),head 10)) :=
  rfl

/-- A release admission that checks signer 21 at nonce zero has no counterpart over the view. -/
example : ¬ ∃ admit, ResourceLedgerBridge.SameAdmission {context with admission := (fun s _ _ =>
    if ((s.accounts 21).getD {}).nonce = 0 then none else some (.structural 1))} admit :=
  no_same_admission _ attempt 21 0 fun _ => by simp

end LEE.V041.SignedLedger.Examples
