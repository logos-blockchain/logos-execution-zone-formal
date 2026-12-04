import MixedNativeSettlement

/-! The same three-unit native body occurs at physical slots 1 and 3. The
private payer and first occurrence open under the two-leaf historical root.
The second occurrence needs the four-leaf root. -/
set_option autoImplicit false
namespace LEE.V041.MixedNative.Examples
open SpendBinding (Commitment Digest Account Action Preimage symbolic)
open NativeCreditWire (Amount limit balanceCell)

def payer := 9
def terms : Terms := ⟨20,30,⟨7,by decide⟩,⟨2,by decide⟩⟩
def oldAccount : Account := ⟨40,balanceCell 4⟩
def predecessor : Commitment := .account payer oldAccount
def publication : SettlementAtomicity.Publication := ⟨NativeCreditWire.body 3 payer 3,none⟩
def gap : Commitment := .dummy 66
def early : Digest := .node (.leaf predecessor) (.leaf publication.commitment)
def late : Digest := .node early (.node (.leaf gap) (.leaf publication.commitment))
def w : Witness Digest :=
  ⟨.update payer oldAccount 0 [.leaf publication.commitment],41,true,true,
   ⟨publication.body,none,1,[.leaf predecessor],1⟩,
   ⟨publication.body,none,3,[.leaf gap,early],2⟩⟩

def head (recipientBalance : Nat) : Head := {
  accounts := fun n => if n = terms.recipient then some ⟨recipientBalance,5,71⟩
    else if n = terms.inbox then some ⟨6,8,81⟩ else none
  leaves := [predecessor,publication.commitment,gap,publication.commitment]
  registered := [predecessor,gap]
  roots := [4,2]
  spent := [2010]
  publications := [(1,publication),(3,publication)]
  bindings := fun n => if n = payer then some 900 else none}

def rootOf (cs : List Commitment) := cs.length
def rootId : Digest → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node a b => rootId a+rootId b
def keys (owner : Nat) := owner+1
def hash : Preimage → Nat
  | .message key leaf position => (if leaf = publication.commitment then 100 else 200)+key+position
  | .update leaf key =>
    (if leaf = predecessor then 1000 else if leaf = .account payer {} then 2000
     else if leaf = .account payer ⟨41,balanceCell 1⟩ then 3000
     else if leaf = .account payer ⟨41,balanceCell 2⟩ then 4000 else 5000)+key
  | .dummy n => 3000+n
def rank : Commitment → Nat
  | .dummy n => n+1
  | _ => 0
def dummyId (nf seed : Nat) := nf+seed

def plan : Prepared := ⟨payer,41,⟨4,7,10,3,1,⟨payer,20,7⟩,⟨payer,30,2⟩⟩,
  (1010,2),(111,2),(113,4),112,115⟩
theorem prepared : prepare symbolic keys hash rootId dummyId w terms = some plan := rfl

def actions : List (Action Digest) := [w.first.action,w.second.action,.account w.receiver]
theorem openings (b : Nat) :
    SettlementSpend.Opens symbolic keys hash rootId (head b).leaves actions plan.rows := by
  have old : SpendBinding.KnownRoot symbolic (head b).leaves early :=
    ⟨[predecessor,publication.commitment],[gap,publication.commitment],1,rfl,by decide,rfl⟩
  have current : SpendBinding.KnownRoot symbolic (head b).leaves late :=
    ⟨(head b).leaves,[],2,rfl,by change 4 ≤ 4; decide,rfl⟩
  change List.Forall₂ _ [w.first.action,w.second.action,.account w.receiver] [(111,2),(113,4),(1010,2)]
  apply List.Forall₂.cons
  · exact ⟨early,rfl,old,rfl⟩
  apply List.Forall₂.cons
  · exact ⟨late,rfl,current,rfl⟩
  exact .cons ⟨early,rfl,old,rfl⟩ .nil

def received (b : Nat) := run rootOf (head b) (head b) rank plan
def finalHead (b : Nat) := SettlementAtomicity.durable (head b) (received b)

/-- The two actual recipient executions are quiet. Both position-bound
nullifiers enter the durable spent set along with the private predecessor.
Digest order puts the successor first and the two message fillers after it. -/
theorem main_receipt :
    received 5 = .main (finalHead 5,[]) ∧
    (finalHead 5).accounts 20 = some ⟨12,5,71⟩ ∧
    (finalHead 5).accounts 30 = some ⟨8,8,81⟩ ∧
    (finalHead 5).spent = [111,113,1010,2010] ∧
    (finalHead 5).leaves = (head 5).leaves ++ [.account payer ⟨41,balanceCell 1⟩,.dummy 112,.dummy 115] ∧
    (finalHead 5).publications = [(1,publication),(3,publication)] ∧
    (finalHead 5).roots = [7,4,2] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Overflow at the business recipient causes charged fallback. Only the
original 4-unit predecessor is spent. Both publication occurrences remain
claimable and neither message filler nor the main successor enters the tree. -/
theorem fallback_receipt :
    received limit = .reverted .creditOverflow (finalHead limit,[]) ∧
    (finalHead limit).accounts 20 = some ⟨limit,5,71⟩ ∧
    (finalHead limit).accounts 30 = some ⟨8,8,81⟩ ∧
    (finalHead limit).spent = [1010,2010] ∧
    (finalHead limit).leaves = (head limit).leaves ++ [.account payer ⟨41,balanceCell 2⟩] ∧
    (finalHead limit).publications = [(1,publication),(3,publication)] ∧
    (finalHead limit).roots = [5,4,2] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Even on the overflowing public head, stateful admission checks both
submitted claim rows before fee selection. A repeat of one claim similarly
fails before replay, although both native receives would have succeeded. -/
theorem rejected_inputs :
    (let stale := {head limit with spent := [111]}
     run rootOf stale stale rank plan = .rejected (.spentNullifier 111)) ∧
    (let repeated := {w with second := w.first}
     ∃ p, prepare symbolic keys hash rootId dummyId repeated terms = some p ∧
       run rootOf (head limit) (head limit) rank p = .rejected .duplicateNullifiers) ∧
    privateRun {w with rootMarked := false} terms = none := by
  exact ⟨rfl,⟨_,rfl,rfl⟩,rfl⟩

/-- A fresh root after the revert names a different public recipient and a
one-unit reserve. Its 2-unit predecessor is the fee-only successor at slot 4.
The exact same message witnesses at slots 1 and 3 are reused. -/
def resumed : Witness Digest :=
  {w with receiver := .update payer ⟨41,balanceCell 2⟩ 4 [.empty,.node .empty .empty,late],
          nextNonce := 42}
def resumedTerms : Terms := {terms with recipient := 21, reserve := ⟨1,by decide⟩}
def resumedPlan : Prepared :=
  ⟨payer,42,⟨2,5,8,1,0,⟨payer,21,7⟩,⟨payer,30,1⟩⟩,(4010,5),(111,2),(113,4),112,115⟩
def resumedOutcome := run rootOf (finalHead limit) (finalHead limit) rank resumedPlan
def resumedHead := SettlementAtomicity.durable (finalHead limit) resumedOutcome

theorem resumed_openings :
    SettlementSpend.Opens symbolic keys hash rootId (finalHead limit).leaves
      [resumed.first.action,resumed.second.action,.account resumed.receiver] resumedPlan.rows := by
  let feeNote : Commitment := .account payer ⟨41,balanceCell 2⟩
  have old : SpendBinding.KnownRoot symbolic (finalHead limit).leaves early :=
    ⟨[predecessor,publication.commitment],[gap,publication.commitment,feeNote],1,rfl,by decide,rfl⟩
  have four : SpendBinding.KnownRoot symbolic (finalHead limit).leaves late :=
    ⟨(head limit).leaves,[feeNote],2,rfl,by decide,rfl⟩
  have five : SpendBinding.KnownRoot symbolic (finalHead limit).leaves
      (.node late (.node (.node (.leaf feeNote) .empty) (.node .empty .empty))) :=
    ⟨(finalHead limit).leaves,[],3,rfl,by change 5 ≤ 8; decide,rfl⟩
  change List.Forall₂ _ _ [(111,2),(113,4),(4010,5)]
  apply List.Forall₂.cons
  · exact ⟨early,rfl,old,rfl⟩
  apply List.Forall₂.cons
  · exact ⟨late,rfl,four,rfl⟩
  exact .cons ⟨_,rfl,five,rfl⟩ .nil

theorem spend_both_after_fallback :
    prepare symbolic keys hash rootId dummyId resumed resumedTerms = some resumedPlan ∧
    resumedOutcome = .main (resumedHead,[]) ∧
    resumedHead.spent = [111,113,4010,1010,2010] ∧
    resumedHead.leaves = (finalHead limit).leaves ++ [.account payer ⟨42,balanceCell 0⟩,.dummy 112,.dummy 115] ∧
    resumedHead.accounts 21 = some ⟨7,0,0⟩ ∧ resumedHead.accounts 30 = some ⟨9,8,81⟩ ∧
    resumedHead.accounts 20 = some ⟨limit,5,71⟩ ∧
    run rootOf (finalHead limit) resumedHead rank resumedPlan = .rejected (.spentNullifier 111) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end LEE.V041.MixedNative.Examples
