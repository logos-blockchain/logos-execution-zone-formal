import ComponentResourceLedger
import PublicLedgerControls

/-! The abstract ledger retains the resources used by the settlement checks.
The two candidate journals come from the offered envelope and the actual
activation log. Selection, public writes and resource updates occur inside
the ideal component. -/
set_option autoImplicit false
namespace LEE.V041.ResourceLedgerBridge
open ReplaySettlement (Entry Guest Preparation Envelope)
open WorkStack (Actor)
open LEE.Component

abbrev State := ResourceLedger.State Nat SpendBinding.Commitment Nat Nat Nat
abbrev Journal := ResourceLedger.Journal Nat SpendBinding.Commitment Nat Nat

def view (s : SettlementAtomicity.Ledger) : State :=
  ⟨PublicLedgerBridge.view s,s.leaves,s.registered,s.roots,s.spent,s.bindings⟩

def mainJournal (program : Actor → Nat) (g : Guest) (p : Preparation) (env : Envelope)
    (log : List Entry) : Journal :=
  {notes := env.notes, publications := (PublicLedgerBridge.publications program g p log).map (·.commitment),
   nullifiers := env.spends.map Prod.fst, bindings := env.bindings}

def feeJournal (env : Envelope) : Journal :=
  match env.fallback with
  | none => {}
  | some fee =>
    {notes := [fee.commitment], nullifiers := [fee.spend.1],
     bindings := env.bindings.filter fun b => b.1 == fee.crossing.presentedSender}

/-- The abstraction erases account nonces even at an address with known data.
An arbitrary policy that examines the signer's nonce needs an additional input. -/
theorem forgets_nonce :
    ∃ s t : SettlementAtomicity.Ledger, view s = view t ∧ s.accounts 0 ≠ t.accounts 0 := by
  let s : SettlementAtomicity.Ledger := {accounts := fun _ => some {data := 3}}
  let t : SettlementAtomicity.Ledger := {accounts := fun _ => some {data := 3,nonce := 1}}
  exact ⟨s,t,rfl,by decide⟩

end LEE.V041.ResourceLedgerBridge
