import ReplaySettlementFees

/-! The same canonical private root and low callback are frozen for three validation
heads. Both the public and private programs emit. A prefix in the private activation log
is deliberately retained to test that only new activations can publish. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement.Threshold
open WorkStack (Actor Call Side Token)
open SettlementAtomicity hiding settle
open LEE.Settlement (Outcome)
open SpendBinding (Commitment)

def rootCall : Call := ⟨none,7,0⟩
def visit : Call := ⟨some (.hidden 7),13,1⟩
def low : Call := ⟨some (.visible 13),7,2⟩
def word := [Token.toPublic visit,.toPrivate low,.endPrivate,.endPublic]
def deferred (tag : UInt8) : Deferred := ⟨(77,9),[tag]⟩

def guest : Guest := fun actor d n => match actor,d.sender,d.message with
  | .hidden 7, none, 0 => some ⟨⟨n+1,[(.visible 13,1)]⟩,[1],[deferred 1]⟩
  | .visible 13, some (.hidden 7), 1 =>
    some ⟨⟨n+1,[(.hidden 7,if n < 10 then 2 else 3)]⟩,[n],[deferred 2]⟩
  | .hidden 7, some (.visible 13), _ => some ⟨⟨n+1,[]⟩,[],[]⟩
  | _,_,_ => none

def start : Side := ⟨fun _ => 0,[(rootCall,0)]⟩
private def write (s : Nat → Nat) (a n : Nat) := fun x => if x = a then n else s x

def frozen : Preparation :=
  ⟨7,0,start,[[low]],word,⟨write (write start.state 7 1) 7 2,start.inputs ++ [(rootCall,0),(low,1)]⟩⟩

def head (n : Nat) : Ledger :=
  { accounts := fun a => if a = 13 then some {data := n} else none,
    bindings := fun a => if a = 77 then some 9 else none }

def publicFinal (n : Nat) : Side := ⟨write (publicSide (head n)).state 13 (n+1),[(visit,n)]⟩
def envelope : Envelope := {externalFee := true, signers := [(21,8)]}
def root (leaves : List Commitment) := leaves.length

theorem prepared_at_two : frozen.Valid guest ∧
    .ok (publicFinal 2) ∈ Tagged.publicRun (erase guest) (publicSide (head 2)) frozen.word := by
  exact ⟨Tagged.private_iff_fuel.mpr ⟨20,rfl⟩,Tagged.public_iff_fuel.mpr ⟨20,rfl⟩⟩

theorem at_four : .ok (publicFinal 4) ∈ Tagged.publicRun (erase guest)
    (publicSide (head 4)) frozen.word := Tagged.public_iff_fuel.mpr ⟨20,rfl⟩

theorem at_ten : .error (.crossMessageMismatch 1) ∈ Tagged.publicRun (erase guest)
    (publicSide (head 10)) frozen.word := Tagged.public_iff_fuel.mpr ⟨20,rfl⟩

def pub (emitter : Nat) (tag : UInt8) : Publication := ⟨⟨(emitter,emitter),(77,9),[tag]⟩,none⟩

/-- Durable data at both the executing public account and the external signer, followed by
the actual event receipt and indexed stored messages. -/
def view : Outcome Fault (Ledger × List Nat) →
    Outcome Fault (Option PublicAccount × Option PublicAccount × List Nat × List (Nat × Publication))
  | .rejected e => .rejected e
  | .main (s,xs) => .main (s.accounts 13,s.accounts 21,xs,s.publications)
  | .reverted e (s,xs) => .reverted e (s.accounts 13,s.accounts 21,xs,s.publications)

def observation (pre live : Ledger) (env := envelope) :=
  Part.map view (settle idOf guest root pre live 100 frozen env)

/-- At four the public guest sees four, writes five, and publishes before the private
root in the durable diff. The private prefix produces no duplicate publication. -/
theorem low_main :
    .main (some {data := 5},some {nonce := 1,key := 8},[Nat.pair 13 4],
      [(0,pub 13 2),(1,pub 7 1)]) ∈ observation (head 4) (head 4) :=
  Part.mem_map view (of_run (env := envelope) rfl at_four)

/-- At ten the guest has already run; its attempted data, event and publication all
disappear. The external signer still advances exactly once. -/
theorem high_external :
    .reverted (.crossMessageMismatch 1) (some {data := 10},some {nonce := 1,key := 8},[],[]) ∈
      observation (head 10) (head 10) :=
  Part.mem_map view (of_run (env := envelope) rfl at_ten)

theorem high_unfunded :
    .rejected (.crossMessageMismatch 1) ∈ observation (head 10) (head 10) {envelope with externalFee := false} :=
  Part.mem_map view (of_run (env := {envelope with externalFee := false}) rfl at_ten)

/-- The identical successful wire at validation still rejects on application if the
clear publications have lost their recipient binding at that application head. -/
theorem switched_application_rejects :
    .rejected (.unboundAtApply 77) ∈ observation (head 4) {head 4 with bindings := fun _ => none} :=
  Part.mem_map view (of_run (env := envelope) rfl at_four)

/-- At validation the same missing publication binding is a chargeable post-execution
error. A mismatching callback is diagnosed before that binding check. -/
theorem validation_priority :
    let without (n : Nat) := {head n with bindings := fun _ => none}
    (.reverted (.unbound 77) (some {data := 4},some {nonce := 1,key := 8},[],[]) ∈
      observation (without 4) (without 4)) ∧
    (.reverted (.crossMessageMismatch 1) (some {data := 10},some {nonce := 1,key := 8},[],[]) ∈
      observation (without 10) (without 10)) := by
  dsimp only
  constructor
  · exact Part.mem_map view (of_run (env := envelope) (pre := {head 4 with bindings := fun _ => none})
      (live := {head 4 with bindings := fun _ => none}) rfl at_four)
  · exact Part.mem_map view (of_run (env := envelope) (pre := {head 10 with bindings := fun _ => none})
      (live := {head 10 with bindings := fun _ => none}) rfl at_ten)

/-- The only private-to-public receiver in the prepared threshold word is account
13. For a separate native fee inbox at 19, even a decoder that accepts every payload
cannot manufacture a fee proof from the visit or its callback. -/
theorem no_proof_fee_at_other_inbox (decodeAmount : Call → Option Nat)
    (encode : Nat → List UInt8 → List UInt8) (payer : Payer) (amount : Nat) :
    feeOnly encode payer 19 amount (credits decodeAmount frozen.word) = none := by
  by_cases short : payer.preBalance < amount
  · simp [feeOnly,short]
  · cases received : decodeAmount visit <;> simp only [visit] at received <;>
      simp [feeOnly,short,credits,frozen,word,visit,List.filterMap_cons,received]

end LEE.V041.ReplaySettlement.Threshold
