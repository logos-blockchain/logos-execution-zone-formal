import PreparedAccount

/-! A synchronous numeric guest debits its own private cell and credits the public
callee. The update opens a nonzero historical position. The ledger has since grown. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement.AccountUpdate.Example
open SpendBinding (Account Commitment Digest Preimage)
open WorkStack (Call Side)
open NativeCreditWire (balanceCell)

private def owner := 7
private def recipient := 9
private def key := 2
private def advance (k n : Nat) := Nat.pair k n
private def hash : Preimage → Nat
  | .update (.account a version) k => Nat.pair a (Nat.pair k version.nonce)
  | _ => 0
private def previous : Account := ⟨3,balanceCell 4⟩
private def w : Opening := ⟨previous,1,[.leaf (.dummy 8)],2⟩
private def past : List Commitment := [.dummy 8,.account owner previous]
private def rootId (r : Digest) := if r = SpendBinding.tree past 0 1 then 11 else 0
private def head : SettlementAtomicity.Ledger :=
  { accounts := fun id => if id = recipient then some {data := 10} else none,
    leaves := past ++ [.dummy 9], registered := past ++ [.dummy 9], roots := [11] }

private def guest : Guest := fun actor d before =>
  match actor,d.sender with
  | .hidden 7,none =>
    if d.message ≤ before then some ⟨⟨before - d.message,[(.visible recipient,d.message)]⟩,[],[]⟩
    else none
  | .visible 9,some (.hidden 7) => some ⟨⟨before + d.message,[]⟩,[],[]⟩
  | _,_ => none

private def entry : Call := ⟨none,owner,3⟩
private def credit : Call := ⟨some (.hidden owner),recipient,3⟩
private def initial : Side := ⟨fun id => if id = owner then 4 else 0,[]⟩
private def prepared : Preparation :=
  ⟨owner,3,initial,[[]],[.toPublic credit,.endPublic],
    ⟨fun id => if id = owner then 1 else initial.state id,[(entry,4)]⟩⟩
private def pub : Side :=
  ⟨fun id => if id = recipient then 13 else (publicSide head).state id,[(credit,10)]⟩
private def note : Commitment := .account owner ⟨advance key previous.nonce,balanceCell 1⟩
private def env : Envelope := {notes := [note],spends := [(nullifier hash key owner w,11)]}
private def applied :=
  finish idOf guest List.length head head 100 (transaction idOf guest prepared env) (.ok pub)

theorem debit_four_to_one :
    prepared.Valid guest ∧
    envelope? hash rootId advance key prepared w head.leaves [] [] none = some env ∧
    ∃ f, .main (f,[]) ∈ settle idOf guest List.length head head 100 prepared env ∧
      (f.accounts recipient).map (·.data) = some 13 ∧
      f.leaves = head.leaves ++ [note] ∧ f.spent = [nullifier hash key owner w] := by
  have run : .ok pub ∈ Tagged.publicRun (erase guest) (publicSide head) prepared.word :=
    Tagged.public_iff_fuel.mpr ⟨16,rfl⟩
  have receipt : applied ∈ settle idOf guest List.length head head 100 prepared env := of_run rfl run
  exact ⟨Tagged.private_iff_fuel.mpr ⟨16,rfl⟩,rfl,_,receipt,rfl,rfl,rfl⟩

/-- Changing both the claimed version and the starting cell to five passes the
balance comparison. The original historical path still authenticates four. -/
theorem substituted_predecessor_refused :
    let other := { prepared with initial := ⟨fun _ => 5,[]⟩ }
    let wrong := { w with previous := ⟨previous.nonce,balanceCell 5⟩ }
    envelope? hash rootId advance key other wrong head.leaves [] [] none = none := rfl

/-- A genuine path also fails if the private executor started with a different value. -/
theorem wrong_initial_cell_refused :
    envelope? hash rootId advance key { prepared with initial := ⟨fun _ => 5,[]⟩ }
      w head.leaves [] [] none = none := rfl

end LEE.V041.ReplaySettlement.AccountUpdate.Example
