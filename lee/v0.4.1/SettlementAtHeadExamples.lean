import SettlementAtHead

/-! Two validations and applications in series. The same public actor reenters itself,
and then rotates its key as a signer. The second validation reads the first applied ledger. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement.AtHeadExamples
open SettlementAtomicity hiding settle
open WorkStack (Call Side Token)

private def guest : Guest := fun a d n => match a,d.sender with
  | .hidden 7, none => some ⟨⟨n,[(.visible 13,d.message)]⟩,[],[]⟩
  | .visible 13, some (.hidden 7) =>
    some ⟨⟨n+1,[(.visible 13,d.message-1)]⟩,[n],[]⟩
  | .visible 13, some (.visible 13) => some ⟨⟨n+d.message,[]⟩,[n],[]⟩
  | _,_ => none

private def visit (amount : Nat) : Call := ⟨some (.hidden 7),13,amount⟩
private def again (amount : Nat) : Call := ⟨some (.visible 13),13,amount-1⟩
private def write (cells : Nat → Nat) (a value : Nat) := fun k => if k = a then value else cells k
private def blank : Side := ⟨fun _ => 0,[]⟩
private def prepared (amount : Nat) : Preparation :=
  ⟨7,amount,blank,[[]],[.toPublic (visit amount),.endPublic],
    ⟨write blank.state 7 0,[(⟨none,7,amount⟩,0)]⟩⟩

private def finalPublic (s : Ledger) (amount : Nat) : Side :=
  let cells := (publicSide s).state
  let n := cells 13
  ⟨write (write cells 13 (n+1)) 13 (n+1+(amount-1)),[(visit amount,n),(again amount,n+1)]⟩

private theorem preparation_valid (amount : Nat) : (prepared amount).Valid guest :=
  Tagged.private_iff_fuel.mpr ⟨12,rfl⟩

private theorem replay (s : Ledger) (amount : Nat) :
    .ok (finalPublic s amount) ∈ Tagged.publicRun (erase guest) (publicSide s) (prepared amount).word :=
  Tagged.public_iff_fuel.mpr ⟨12,rfl⟩

private def env (key : Nat) : Envelope := {externalFee := true, signers := [(13,key)]}
private def root (xs : List SpendBinding.Commitment) := xs.length
private def commit (s : Ledger) (amount key : Nat) :=
  settle idOf guest root s s 100 (prepared amount) (env key)

private def after (s : Ledger) (amount key : Nat) :=
  durable s (finish idOf guest root s s 100 (transaction idOf guest (prepared amount) (env key))
    (.ok (finalPublic s amount)))

private def seen (n : Nat) := [Nat.pair 13 n,Nat.pair 13 (n+1)]

private theorem committed (s : Ledger) (amount key : Nat) :
    .main (after s amount key,seen ((publicSide s).state 13)) ∈ commit s amount key :=
  of_run (env := env key) rfl (replay s amount)

private def ten : Ledger :=
  {accounts := fun a => if a = 13 then some {data := 10,nonce := 4,key := 8} else
    if a = 21 then some {data := 6} else none}

/-- The two receipts contain 10 and 11, then 13 and 14. The successive data values
are 13 and 17, the signing nonce advances twice, and account 21 retains its data. -/
theorem serial_validation :
    (prepared 3).Valid guest ∧ (prepared 4).Valid guest ∧
    ∃ first second, .main (first,seen 10) ∈ commit ten 3 19 ∧
      .main (second,seen 13) ∈ commit first 4 20 ∧
      first.accounts 13 = some {data := 13,nonce := 5,key := 19} ∧
      second.accounts 13 = some {data := 17,nonce := 6,key := 20} ∧
      first.accounts 21 = ten.accounts 21 ∧ second.accounts 21 = ten.accounts 21 := by
  exact ⟨preparation_valid _,preparation_valid _,_,_,committed ten 3 19,
    committed (after ten 3 19) 4 20,rfl,rfl,rfl,rfl⟩

end LEE.V041.ReplaySettlement.AtHeadExamples
