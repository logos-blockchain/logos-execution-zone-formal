import SettlementAtomicityApply

/-! # Native data under public writes and signer rotation -/
set_option autoImplicit false
namespace LEE.V041.SettlementNativeFee
open SettlementAtomicity

def publicBalance (ledger : Ledger) (address : Nat) := ((ledger.accounts address).getD {}).data

private def signerAt (address : Nat) (old : Option PublicAccount) (signer : Nat × Nat) : Option PublicAccount :=
  if address = signer.1 then
    let account := old.getD {}
    some {account with nonce := account.nonce + 1,key := signer.2}
  else old

private theorem rotations_keep_data (xs : List (Nat × Nat)) (address : Nat) (old : Option PublicAccount) :
    ((xs.foldl (signerAt address) old).getD {}).data = (old.getD {}).data := by
  induction xs generalizing old with
  | nil => rfl
  | cons head rest ih =>
    rw [List.foldl_cons, ih]
    by_cases same : address = head.1 <;> simp [signerAt,same]

theorem balance_after {r pre d post xs} (applied : Applied r pre d post xs) (address : Nat) :
    publicBalance post address = (((d.writes.lookup address).orElse (fun _ => pre.accounts address)).getD {}).data := by
  unfold publicBalance
  rw [applied.accounts]
  exact rotations_keep_data _ _ _

end LEE.V041.SettlementNativeFee
