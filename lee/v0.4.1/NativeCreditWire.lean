import Model
import SettlementAtomicity

/-! The tagged native transaction uses a Borsh enum with `Credit` at index
one, followed by a little-endian u128. The account's native balance cell
encodes zero as the empty byte string. Addresses stand for canonical account
IDs in the native examples; a sealed body is supplied by its opening.
-/
set_option autoImplicit false
namespace LEE.V041.NativeCreditWire
open SpendBinding (Body)
open SettlementAtomicity (Publication)

def limit : Nat := 256^16 - 1
abbrev Amount := Fin (limit+1)

private def bytesLE (n : Nat) : Nat → List UInt8
  | 0 => []
  | k+1 => n.toUInt8 :: bytesLE (n/256) k

private def fromLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * fromLE bs

@[simp] private theorem length_bytes (n k : Nat) : (bytesLE n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [bytesLE,ih]

private theorem read_bytes (n k : Nat) (bound : n < 256^k) : fromLE (bytesLE n k) = n := by
  induction k generalizing n with
  | zero => simpa [fromLE,bytesLE,eq_comm] using (show n = 0 by simpa using bound)
  | succ k ih =>
    have small : n / 256 < 256^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      (by simpa [Nat.pow_succ] using bound)
    change n % 256 + 256 * fromLE (bytesLE (n/256) k) = n
    rw [ih _ small, Nat.mod_add_div]

private theorem fits {n : Nat} (h : n ≤ limit) : n < 256^16 :=
  Nat.lt_of_le_of_lt h (by decide)

def creditBytes (amount : Nat) : List UInt8 := 1 :: bytesLE amount 16

def decodeCredit : List UInt8 → Option Amount
  | tag :: bytes =>
    if tag = 1 ∧ bytes.length = 16 then
      if h : fromLE bytes < limit+1 then some ⟨fromLE bytes,h⟩ else none
    else none
  | [] => none

@[simp] theorem decode_credit (a : Amount) : decodeCredit (creditBytes a.val) = some a := by
  simp [creditBytes,decodeCredit,read_bytes _ _ (fits (Nat.le_of_lt_succ a.isLt)),a.isLt]

def balanceCell (n : Nat) : List UInt8 := if n = 0 then [] else bytesLE n 16

def readBalance (bs : List UInt8) : Option Nat :=
  if bs.isEmpty then some 0
  else if bs.length = 16 ∧ fromLE bs ≠ 0 then some (fromLE bs) else none

@[simp] theorem read_balance {n : Nat} (bound : n ≤ limit) : readBalance (balanceCell n) = some n := by
  by_cases zero : n = 0
  · simp [balanceCell,readBalance,zero]
  · have full : (bytesLE n 16).isEmpty = false := rfl
    simp [balanceCell,readBalance,zero,full,read_bytes _ _ (fits bound)]

def body (source destination amount : Nat) : Body :=
  ⟨(source,0),(destination,0),creditBytes amount⟩

/-- Project only the non-promoted outcome at a public native sender. A
publicly executing target is always promoted in the tag. The caller of this
adapter has chosen a private canonical target and declined optional promotion. -/
def issueResponse (source destination : Nat) (ctx : Actor.Context) (amount : Amount)
    (balance : Nat) : Option (Nat × Publication) := do
  if balance > limit then none else
  let (.asyncCredit dest n, post) ← (Actor.native limit source id balance
    (ctx,.transfer destination amount)).toOption | none
  return (post,⟨⟨(source,0),(dest.account,dest.program),creditBytes n⟩,none⟩)

theorem issue_iff {source destination ctx amount balance out} :
    issueResponse source destination ctx amount balance = some out ↔
      Actor.nativeId source ∈ ctx.grants ∧ amount.val ≤ balance ∧ balance ≤ limit ∧
      out = (balance-amount.val,⟨body source destination amount.val,none⟩) := by
  by_cases bounded : balance ≤ limit
  · by_cases grant : Actor.nativeId source ∈ ctx.grants <;> by_cases funded : amount.val ≤ balance <;>
      simp [issueResponse,Nat.not_lt_of_ge bounded,bounded,Actor.native,grant,funded,body,Except.toOption,eq_comm]
    rfl
  · simp [issueResponse,bounded,Nat.lt_of_not_ge bounded]

/-- The entry for a consumed async body restores its recorded sender and
supplies no grants. The native actor still checks that sender's program. -/
def receive (destination : Nat) (b : Body) (balance : Nat) : Option Nat := do
  if b.to ≠ (destination,0) then none else
  let amount ← decodeCredit b.payload
  let (.quiet,post) ← (Actor.native limit destination id balance
    (⟨some ⟨b.from_.1,b.from_.2⟩,[]⟩,.credit amount)).toOption | none
  return post

theorem receive_target {dst b balance post} (ok : receive dst b balance = some post) : b.to = (dst,0) := by
  by_contra mismatch
  simp [receive,mismatch] at ok

theorem receive_body (src dst : Nat) (amount : Amount) (balance : Nat) :
    receive dst (body src dst amount.val) balance =
      if balance + amount.val ≤ limit then some (balance+amount.val) else none := by
  by_cases bound : balance + amount.val ≤ limit <;>
    simp [receive,body,Actor.native,Actor.nativeId,bound,Except.toOption]

theorem foreign_sender (b : Body) (foreign : b.from_.2 ≠ 0) (who balance : Nat) :
    receive who b balance = none := by
  by_cases target : b.to = (who,0)
  · cases decoded : decodeCredit b.payload <;>
      simp [receive,target,decoded,Actor.native,Actor.nativeId,foreign,Except.toOption]
  · simp [receive,target]

end LEE.V041.NativeCreditWire
