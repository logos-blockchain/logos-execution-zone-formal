import NativePublicationRefinement

/-! Seven native units are deferred to a private receiver. A previously
recorded dummy leaf and receiver account leaf put the first catalog entry
at physical position 2. The later private root opens the account and message
under distinct actual roots, and runs the native recipient before forming its
two-row journal. The retry reapplies the already validated claim to the live
post-claim head. -/
set_option autoImplicit false
namespace LEE.V041.NativePublicationExamples
open SpendBinding (Commitment Digest Account Action Preimage symbolic)
open NativeCreditWire (Amount balanceCell readBalance)
open SettlementAtomicity (Tx Journal)

private def src := 3
private def dst := 9
private def seven : Amount := ⟨7,by decide⟩
private def pre : Account := ⟨20,balanceCell 4⟩
private def gap : Commitment := .dummy 77
private def predecessor : Commitment := .account dst pre
private def issued := NativeTransferIssue.publication src dst seven
private def funded : Commitment := .account dst ⟨21,balanceCell 11⟩
private def initial : SettlementAtomicity.Ledger := {
  accounts := fun n => if n = src then some ⟨12,8,20⟩ else none
  leaves := [gap,predecessor]
  registered := [gap,predecessor]
  roots := [2]
  bindings := fun n => if n = dst then some 900 else none}

private def rootOf (cs : List Commitment) := cs.length
private def rootId : Digest → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node a b => rootId a + rootId b

private def keys (n : Nat) := 10+n
private def hash : Preimage → Nat
  | .message k c pos => (if c = issued.commitment then 100 else 200) + k + pos
  | .update c k => (if c = predecessor then 1000 else 2000) + k
  | .dummy n => 3000+n
private def dummyId (nf seed : Nat) := nf+seed
private def replay : SettlementAtomicity.Replay := fun _ => []
private def issue := NativeTransferIssue.transaction [(src,21)] src dst ⟨none,[Actor.nativeId src]⟩ seven
private def run (validation live : SettlementAtomicity.Ledger) (tx : Tx) :=
  SettlementAtomicity.settle rootOf validation live replay tx
private def sent := SettlementAtomicity.durable initial (run initial initial issue)

private def w : NativeClaimJournal.Witness Digest :=
  ⟨.update dst pre 1 [.leaf gap],21,issued.body,none,2,[.empty,.node (.leaf gap) (.leaf predecessor)],6⟩

private def prepared := NativeClaimJournal.prepare symbolic keys hash rootId dummyId w true false
private def j : Journal := prepared.getD {}
private def claim := NativeClaimJournal.transaction j
private def paid := SettlementAtomicity.durable sent (run sent sent claim)

private theorem account_open : SpendBinding.Admitted symbolic sent.leaves w.account := by
  exact ⟨.node (.leaf gap) (.leaf predecessor),rfl,
    [gap,predecessor],[issued.commitment],1,rfl,by decide,rfl⟩

private theorem message_open : SpendBinding.Admitted symbolic sent.leaves w.message := by
  refine ⟨.node (.node (.leaf gap) (.leaf predecessor)) (.node (.leaf issued.commitment) .empty),rfl,
    [gap,predecessor,issued.commitment],[],2,rfl,by decide,rfl⟩

/-- The public grant debits 12 to 5 and rotates the signer's key. The receiver
is absent from the public account table and has its recovery registered. -/
theorem funded_public_issuance :
    run initial initial issue = .main (sent,[]) ∧ initial.bindings dst = some 900 ∧
    sent.accounts src = some ⟨5,9,21⟩ ∧ sent.accounts dst = none ∧
    sent.publications = [(2,issued)] ∧ sent.leaves = [gap,predecessor,issued.commitment] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Spend row zero is for the message at position 2, while commitment zero
is the actual funded receiver successor (nonce 21, native balance 11).
The account proof uses root 2 and the message proof uses root 3. -/
theorem funded_private_claim :
    prepared = some j ∧
    SettlementSpend.Opens symbolic keys hash rootId sent.leaves (w.actions true) j.spends ∧
    hash (w.message.preimage keys) = 121 ∧ j.spends = [(121,3),(1019,2)] ∧
    j.notes = [funded,.dummy 127] ∧
    run sent sent claim = .main (paid,[]) ∧ paid.accounts src = some ⟨5,9,21⟩ ∧
    paid.leaves = [gap,predecessor,issued.commitment,funded,.dummy 127] ∧
    paid.spent = [121,1019] ∧ readBalance (balanceCell 11) = some 11 := by
  exact ⟨rfl,NativeClaimJournal.prepared_opens (show prepared = some j from rfl) account_open message_open,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Reapplying that candidate to the advanced head fails at its first
nullifier. Both the new receiver account and the publication catalog survive. -/
theorem retry_leaves_paid_state :
    run sent paid claim = .rejected (.spentNullifier 121) ∧
    SettlementAtomicity.durable paid (run sent paid claim) = paid ∧ paid.publications = [(2,issued)] :=
  ⟨rfl,rfl,rfl⟩

/-- Record all three decisions in the settlement spend history. The retry
adds a decision and no claimed objects. The two successful openings are
the message occurrence and the receiver's actual predecessor version. -/
theorem issue_claim_retry_history :
    let selected := SettlementAtomicity.select sent replay claim
    SettlementSpend.Trace symbolic keys hash rootId rootOf initial
      [selected,selected,SettlementAtomicity.select initial replay issue] (w.actions true) paid ∧
    (w.actions true).filterMap Action.resource =
      [.publicationAt 2,.accountVersion dst pre] := by
  have start : SettlementSpend.Trace symbolic keys hash rootId rootOf initial [] [] initial := .initial
  have issuedRun := start.record_settlement initial replay issue (now := [])
    (by exact ⟨_,rfl,.nil⟩)
  have spent := issuedRun.record_settlement sent replay claim (now := w.actions true)
    (by exact ⟨_,rfl,funded_private_claim.2.1⟩)
  have retry := spent.record_settlement sent replay claim (now := []) (by rfl)
  exact ⟨retry,rfl⟩

private def owner (a : Nat) : Settlement.Value.Holding Nat :=
  if a = dst then .hidden dst else .public a

private noncomputable def inventory : Settlement.PublicationInventory.State Nat :=
  ⟨Finsupp.single (.public src) 12 + Finsupp.single (.hidden dst) 4,[none,none],∅⟩

/-- The very same successful release receipts instantiate the general
two-step refinement. The release uses leaf 2, the ideal consumes slot 0,
and the initial, pending and redeemed inventories all total 16. -/
theorem sixteen_through_both_receipts :
    let mid := NativePublicationRefinement.inFlight inventory src dst seven
    let last := NativePublicationClaim.post mid 2 src dst seven
    Settlement.Value.Run (NativePublicationRefinement.grants ⟨none,[Actor.nativeId src]⟩ src)
      (Settlement.PublicationInventory.project inventory)
      [.transfer .deferred (.public src) (.hidden dst) 7,.claim 0] (Settlement.PublicationInventory.project last) ∧
    Settlement.Value.total (Settlement.PublicationInventory.project mid) = 16 ∧
    Settlement.Value.total (Settlement.PublicationInventory.project last) = 16 := by
  have aligned : PublicationAlignment.Aligned owner keys hash initial inventory := by
    refine ⟨rfl,?_,?_⟩
    all_goals intro i hi; simp [inventory] at hi
  have balances : NativePublicationRefinement.PublicBalances initial inventory := by
    intro a
    by_cases same : a = src
    · subst a
      simp [inventory,SettlementNativeFee.publicBalance,initial,Finsupp.single_apply]
    · simp [inventory,SettlementNativeFee.publicBalance,initial,Finsupp.single_apply,same,Ne.symm same]
  have holding : readBalance w.receiver.predecessor.data = some (inventory.funds (.hidden dst)) := by
    have old : readBalance w.receiver.predecessor.data = some 4 := rfl
    simpa [inventory,Finsupp.single_apply] using old
  have initialTotal : Settlement.Value.total (Settlement.PublicationInventory.project inventory) = 16 := by
    change Settlement.Value.balances (Finsupp.single (.public src) 12 + Finsupp.single (.hidden dst) 4) +
      Settlement.Value.pending ([] : List (Option (Settlement.Value.Credit Nat))) = 16
    simp [Settlement.Value.pending]
  have both := NativePublicationRefinement.issue_then_claim (src := src) (dst := dst) (n := seven)
    (ctx := ⟨none,[Actor.nativeId src]⟩) aligned balances (by decide) (by decide)
    funded_public_issuance.1 (show w.position = initial.leaves.length from rfl) account_open message_open
    holding funded_private_claim.1 (show run sent sent claim = .main (paid,[]) from rfl)
  exact ⟨both.1,both.2.1.trans initialTotal,both.2.2.1.trans initialTotal⟩

end LEE.V041.NativePublicationExamples
