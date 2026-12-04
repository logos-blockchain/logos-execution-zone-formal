import NativeClaimJournal
import Mathlib.Data.List.Sort

/-! # Two claims, private native root transfer, and proof-funded fee

On tag 34782113 the executor runs claims in list order, then the root and its
subtree, then the fee entry (execution_state.rs:1056–1122,1175–1200). A transfer
to a declared public native recipient promotes its async credit (1509–1531).
This slice has one canonical private native account, a distinct public recipient
and public fee inbox, two private message witnesses, and no extra promotions,
aliases, grants, public signers or new bindings. Authentication is represented
by witness authority and native root marking. The successor nonce, cryptographic
openings and byte order of commitment digests are supplied by the witness model.
-/
set_option autoImplicit false
namespace LEE.V041.MixedNative
open SpendBinding (Hashing Preimage Commitment Action AccountSpend Body)
open SettlementAtomicity (Credit Fault Diff Applied)
open NativeCreditWire (Amount limit balanceCell readBalance)

structure Claim (D : Type) where
  body : Body
  randomness : Option Nat
  position : Nat
  path : List D
  fillerSeed : Nat

def Claim.action {D} (c : Claim D) : Action D := .message c.body c.randomness c.position c.path

structure Witness (D : Type) where
  receiver : AccountSpend D
  nextNonce : Nat
  authorized : Bool
  rootMarked : Bool
  first : Claim D
  second : Claim D

structure Terms where
  recipient : Nat
  inbox : Nat
  send : Amount
  reserve : Amount

def rootGrant (owner : Nat) (marked : Bool) : Actor.Context :=
  ⟨none,if marked then [Actor.nativeId owner] else []⟩

/-- The actor produces its native async response first. Its public destination
makes this response an immediate crossing. The public turn carries no grant. -/
def transfer (owner : Nat) (ctx : Actor.Context) (dest : Nat) (amount : Amount) (balance : Nat) :
    Option (Nat × Credit) := do
  let (.asyncCredit target value,after) ←
    (Actor.native limit owner id balance (ctx,.transfer dest amount)).toOption | none
  return (after,⟨owner,target.account,value⟩)

private theorem granted_transfer (owner dest : Nat) (amount : Amount) (before : Nat) :
    transfer owner (rootGrant owner true) dest amount before =
      if amount.val ≤ before then some (before-amount.val,⟨owner,dest,amount.val⟩) else none := by
  by_cases funded : amount.val ≤ before <;>
    simp [transfer,rootGrant,Actor.native,Actor.nativeId,Except.toOption,funded]

structure Staged where
  predecessor : Nat
  afterFirst : Nat
  afterSecond : Nat
  afterRoot : Nat
  afterFee : Nat
  business : Credit
  fee : Credit
  deriving DecidableEq

def privateRun {D} (w : Witness D) (t : Terms) : Option Staged := do
  let payer := w.receiver.owner
  if !w.authorized || payer == t.recipient || payer == t.inbox || t.recipient == t.inbox then none else
  let pre ← readBalance w.receiver.predecessor.data
  let one ← NativeCreditWire.receive payer w.first.body pre
  let two ← NativeCreditWire.receive payer w.second.body one
  let (rest,business) ← transfer payer (rootGrant payer w.rootMarked) t.recipient t.send two
  let (post,fee) ← transfer payer (rootGrant payer true) t.inbox t.reserve rest
  return ⟨pre,one,two,rest,post,business,fee⟩

def staged (owner : Nat) (t : Terms) (pre a b : Nat) : Staged :=
  ⟨pre,pre+a,pre+a+b,pre+a+b-t.send.val,pre+a+b-t.send.val-t.reserve.val,
   ⟨owner,t.recipient,t.send.val⟩,⟨owner,t.inbox,t.reserve.val⟩⟩

theorem private_run_iff {D} {w : Witness D} {t actual pre src₁ src₂} (a b : Amount)
    (cell : readBalance w.receiver.predecessor.data = some pre)
    (first : w.first.body = NativeCreditWire.body src₁ w.receiver.owner a.val)
    (second : w.second.body = NativeCreditWire.body src₂ w.receiver.owner b.val) :
    privateRun w t = some actual ↔
    w.authorized = true ∧ w.rootMarked = true ∧ w.receiver.owner ≠ t.recipient ∧
    w.receiver.owner ≠ t.inbox ∧ t.recipient ≠ t.inbox ∧
    pre+a.val ≤ limit ∧ pre+a.val+b.val ≤ limit ∧ t.send.val ≤ pre+a.val+b.val ∧
    t.reserve.val ≤ pre+a.val+b.val-t.send.val ∧ actual = staged w.receiver.owner t pre a.val b.val := by
  have noGrant (s : Nat) : transfer w.receiver.owner (rootGrant w.receiver.owner false)
      t.recipient t.send s = none := by
    simp [transfer,rootGrant,Actor.native,Except.toOption]
  simp only [privateRun,cell,first,second,NativeCreditWire.receive_body]
  by_cases placement : w.receiver.owner ≠ t.recipient ∧ w.receiver.owner ≠ t.inbox ∧ t.recipient ≠ t.inbox
  · rcases placement with ⟨p,q,r⟩
    cases auth : w.authorized <;> cases mark : w.rootMarked <;>
      simp [auth,mark,p,q,r,noGrant,granted_transfer,beq_eq_false_iff_ne.mpr]
    all_goals by_cases h₁ : pre+a.val ≤ limit <;> simp [h₁,noGrant,granted_transfer]
    all_goals by_cases h₂ : pre+a.val+b.val ≤ limit <;> simp [h₂,noGrant,granted_transfer]
    all_goals by_cases h₃ : t.send.val ≤ pre+a.val+b.val <;> simp [h₃,granted_transfer]
    all_goals by_cases h₄ : t.reserve.val ≤ pre+a.val+b.val-t.send.val <;> simp [h₄,staged,eq_comm]
  · push_neg at placement
    by_cases p : w.receiver.owner = t.recipient <;> by_cases q : w.receiver.owner = t.inbox <;>
      simp_all [beq_eq_false_iff_ne.mpr]

structure Prepared where
  owner : Nat
  nextNonce : Nat
  st : Staged
  payerRow : SettlementAtomicity.Spend
  firstRow : SettlementAtomicity.Spend
  secondRow : SettlementAtomicity.Spend
  firstFiller : Nat
  secondFiller : Nat

def Prepared.successor (p : Prepared) (bal : Nat) : Commitment :=
  .account p.owner ⟨p.nextNonce,balanceCell bal⟩

def Prepared.rows (p : Prepared) :=
  [p.payerRow,p.firstRow,p.secondRow].insertionSort (fun x y => x.1 ≤ y.1)

def Prepared.notes (p : Prepared) (rank : Commitment → Nat) :=
  [p.successor p.st.afterFee,.dummy p.firstFiller,.dummy p.secondFiller].insertionSort (fun x y => rank x ≤ rank y)

def row {D} (h : Hashing D) (keys : Nat → Nat) (hash : Preimage → Nat)
    (rootId : D → Nat) (a : Action D) : Option SettlementAtomicity.Spend := do
  let r ← SettlementSpend.anchor h a
  return (hash (a.preimage keys),rootId r)

def prepare {D} (h : Hashing D) (keys : Nat → Nat) (hash : Preimage → Nat)
    (rootId : D → Nat) (dummyId : Nat → Nat → Nat) (w : Witness D) (t : Terms) : Option Prepared := do
  let st ← privateRun w t
  let p ← row h keys hash rootId (.account w.receiver)
  let a ← row h keys hash rootId w.first.action
  let b ← row h keys hash rootId w.second.action
  return ⟨w.receiver.owner,w.nextNonce,st,p,a,b,dummyId a.1 w.first.fillerSeed,dummyId b.1 w.second.fillerSeed⟩

theorem prepare_iff {D} {h : Hashing D} {keys hash rootId dummyId w t p} :
    prepare h keys hash rootId dummyId w t = some p ↔
    ∃ st x y z, privateRun w t = some st ∧ row h keys hash rootId (.account w.receiver) = some x ∧
      row h keys hash rootId w.first.action = some y ∧ row h keys hash rootId w.second.action = some z ∧
      p = ⟨w.receiver.owner,w.nextNonce,st,x,y,z,dummyId y.1 w.first.fillerSeed,dummyId z.1 w.second.fillerSeed⟩ := by
  simp [prepare,Option.bind_eq_some_iff,eq_comm (a := p)]

def Prepared.fallback (p : Prepared) : Option SettlementAtomicity.Fallback :=
  SettlementAtomicity.feeOnly (fun bal _ => balanceCell bal)
    ⟨p.owner,p.payerRow,p.nextNonce,p.st.predecessor,[]⟩
    p.st.fee.recipient p.st.fee.amount [p.st.business,p.st.fee]

theorem fallback_eq (p : Prepared) : p.fallback =
    if p.st.predecessor < p.st.fee.amount then none else
      some ⟨p.payerRow,p.successor (p.st.predecessor-p.st.fee.amount),p.st.fee⟩ := by
  simp [Prepared.fallback,SettlementAtomicity.feeOnly,Prepared.successor]

def initialDiff (rank : Commitment → Nat) (p : Prepared) : Diff :=
  {notes := p.notes rank, spends := p.rows}

/-- Stateful admission of the main proof precedes chargeable public replay.
The remaining private/stateless and proof checks are evidence obligations. -/
def admission (head : SettlementAtomicity.Ledger) (rank : Commitment → Nat) (p : Prepared) : Option Fault :=
  if !(p.rows.map Prod.fst).Nodup then some .duplicateNullifiers
  else if !(p.notes rank).Nodup || (p.notes rank).any (fun c => decide (c ∈ head.registered)) then some .staleCommitment
  else SettlementAtomicity.preflight head (initialDiff rank p)

def transaction (head : SettlementAtomicity.Ledger) (rank : Commitment → Nat) (p : Prepared) : SettlementAtomicity.Tx :=
  {admission := admission head rank p,
   main := SettlementAtomicity.nativeCredit limit p.st.business ++ SettlementAtomicity.nativeCredit limit p.st.fee,
   journal := {spends := p.rows, notes := p.notes rank}, fallback := p.fallback}

end LEE.V041.MixedNative
