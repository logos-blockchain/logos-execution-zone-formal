import PreparedAccount
import PreparedLedger
import MixedNative

/-! Two regular native-balance account notes fund fixed prepared transfers to one public
native recipient. Each private root is marked and holds its own native grant. Public
promotion carries the native credit bytes and no grants. This slice has no claims, fees,
padding or asynchronous storage. The marked root and signer's authority stand for an
authorized private witness; the symbolic Merkle paths are checked below. -/
set_option autoImplicit false
namespace LEE.V041.PaymentHistory
open ReplaySettlement (Guest Preparation Envelope erase publicSide)
open ReplaySettlement.AccountUpdate (Opening)
open SpendBinding (Account Commitment Digest Preimage)
open NativeCreditWire (balanceCell)
open WorkStack (Actor Call Side)

inductive Payer where | first | second deriving DecidableEq, Repr

def owner : Payer → Nat | .first => 7 | .second => 8
def key : Payer → Nat | .first => 2 | .second => 5
def funds : Payer → Nat | .first => 4 | .second => 6
def amount : Payer → Nat | .first => 3 | .second => 4
def position : Payer → Nat | .first => 0 | .second => 1
def other : Payer → Payer | .first => .second | .second => .first
def recipient := 9

def previous (i : Payer) : Account := ⟨3,balanceCell (funds i)⟩
def oldNote (i : Payer) : Commitment := .account (owner i) (previous i)
def initialLeaves := [oldNote .first,oldNote .second]
def opening (i : Payer) : Opening := ⟨previous i,position i,[.leaf (oldNote (other i))],2⟩

def advance (k n : Nat) := Nat.pair k n
def hash : Preimage → Nat
  | .update (.account a version) k => Nat.pair a (Nat.pair k version.nonce)
  | _ => 0

def nullifier (i : Payer) := ReplaySettlement.AccountUpdate.nullifier hash (key i) (owner i) (opening i)
def note (i : Payer) : Commitment :=
  .account (owner i) ⟨advance (key i) (previous i).nonce,balanceCell (funds i - amount i)⟩

/-- A two-leaf initial tree grows to a four-slot tree. Root identifiers distinguish
all five reachable ordered logs; identifiers outside this fixture are immaterial. -/
def digest (leaves : List Commitment) := SpendBinding.tree leaves 0 (if leaves.length ≤ 2 then 1 else 2)

def rootId (d : Digest) :=
  if d = digest initialLeaves then 41
  else if d = digest (initialLeaves ++ [note .first]) then 42
  else if d = digest (initialLeaves ++ [note .second]) then 43
  else if d = digest (initialLeaves ++ [note .first,note .second]) then 44
  else if d = digest (initialLeaves ++ [note .second,note .first]) then 45 else 0

def root (leaves : List Commitment) := rootId (digest leaves)

def genesis : SettlementAtomicity.Ledger :=
  { accounts := fun a => if a = recipient then some {data := 10} else none,
    leaves := initialLeaves, registered := initialLeaves, roots := [root initialLeaves] }

/-- The natural in a boundary call is the amount of the canonical Borsh Credit body.
The actual native sender yields the destination and amount. The public native actor
decodes the body, checks the native sender program, and performs checked addition. -/
def guest : Guest := fun actor d before => do
  match actor,d.sender with
  | .hidden who,none =>
    if fit : d.message ≤ NativeCreditWire.limit then
      let marked := who == owner .first || who == owner .second
      let (next,credit) ← MixedNative.transfer who (MixedNative.rootGrant who marked) recipient
        ⟨d.message,Nat.lt_succ_of_le fit⟩ before
      return ⟨⟨next,[(.visible credit.recipient,credit.amount)]⟩,[],[]⟩
    else none
  | .visible who,some (.hidden src) =>
    if who ≠ recipient ∨ d.message > NativeCreditWire.limit then none else
    let next ← NativeCreditWire.receive who (NativeCreditWire.body src who d.message) before
    return ⟨⟨next,[]⟩,[],[]⟩
  | _,_ => none

def credit (i : Payer) : Call := ⟨some (.hidden (owner i)),recipient,amount i⟩
def initial (i : Payer) : Side := ⟨fun a => if a = owner i then funds i else 0,[]⟩

def preparation (i : Payer) : Preparation :=
  ⟨owner i,amount i,initial i,[[]],[.toPublic (credit i),.endPublic],
    ⟨fun a => if a = owner i then funds i - amount i else (initial i).state a,
     [(⟨none,owner i,amount i⟩,funds i)]⟩⟩

def envelope (i : Payer) : Envelope :=
  {notes := [note i],spends := [(nullifier i,root initialLeaves)]}

theorem prepared (i : Payer) : (preparation i).Valid guest := by
  apply Tagged.private_iff_fuel.mpr
  cases i <;> exact ⟨16,rfl⟩

def verifiedAt (i : Payer) (s : SettlementAtomicity.Ledger) : Prop :=
  ReplaySettlement.AccountUpdate.envelope? hash rootId advance (key i) (preparation i)
    (opening i) s.leaves [] [] none = some (envelope i)

theorem prepared_at_ten (i : Payer) :
    verifiedAt i genesis ∧ (preparation i).Valid guest ∧
      (preparation i).final.state (owner i) = funds i - amount i ∧
      genesis.leaves[position i]? = some (oldNote i) :=
  by cases i <;> exact ⟨rfl,prepared _,rfl,rfl⟩

def admission (s : SettlementAtomicity.Ledger) (_ : Preparation) (e : Envelope) : Option SettlementAtomicity.Fault :=
  if e.notes.any (fun c => decide (c ∈ s.registered)) then some .staleCommitment else
    SettlementAtomicity.preflight s {notes := e.notes,spends := e.spends}

def context : PreparedLedger.Context :=
  ⟨guest,fun _ => 0,root,NativeCreditWire.limit,admission⟩
def input (i : Payer) : PreparedLedger.Attempt context.guest :=
  ⟨preparation i,prepared i,envelope i⟩

end LEE.V041.PaymentHistory
