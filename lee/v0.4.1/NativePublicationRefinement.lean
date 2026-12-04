import NativeTransferIssue
import NativePublicationClaim

/-! # Native balances across issuance and redemption

The ordinary send in this fragment has a canonical public payer, a canonical
private receiver with a registered recovery binding, and a deferred delivery.
The source's decoded balance and effective grant determine its debit. A private
receiver opens its predecessor and the published body on the same branch.
-/
set_option autoImplicit false
namespace LEE.V041.NativePublicationRefinement
open SettlementAtomicity (Ledger Replay settle)
open NativeCreditWire (Amount)
open LEE.Settlement.Value (Credit Holding Funds Step)
open LEE.Settlement.PublicationInventory (State defer)
open PublicationAlignment (Aligned)
open SettlementNativeFee (publicBalance)

def PublicBalances (ledger : SettlementAtomicity.Ledger) (s : State Nat) : Prop :=
  ∀ a, s.funds (.public a) = publicBalance ledger a

def credit (src dst : Nat) (n : Amount) : Credit Nat :=
  ⟨.public src,.hidden dst,n.val⟩

def grants (ctx : Actor.Context) (src : Nat) (a : Holding Nat) : Prop :=
  a = .public src ∧ Actor.nativeId src ∈ ctx.grants

noncomputable def remaining (s : State Nat) (src : Nat) (n : Amount) : Funds Nat :=
  s.funds.update (.public src) (s.funds (.public src)-n.val)

noncomputable def inFlight (s : State Nat) (src dst : Nat) (n : Amount) : State Nat :=
  defer s (remaining s src n) (credit src dst n)

private theorem funded {s : State Nat} {src : Nat} {n : Amount}
    (enough : n.val ≤ s.funds (.public src)) :
    s.funds = remaining s src n + Finsupp.single (.public src) n.val := by
  classical
  ext a
  by_cases same : a = .public src
  · subst a
    simp [remaining,Finsupp.coe_update,Nat.sub_add_cancel enough]
  · simp [remaining,Finsupp.coe_update,Finsupp.single_apply,same,Ne.symm same]

/-- Accepted source transactions refine the deferred native transfer with
the same full public balance projection and the same actual tree position.
Arbitrary private holdings and older pending occurrences may already exist. -/
theorem issue_refines {owner keys hash pre s r replay signers src dst ctx n final events}
    (prior : Aligned owner keys hash pre s) (balances : PublicBalances pre s)
    (sender : owner src = .public src) (recipient : owner dst = .hidden dst)
    (accepted : settle r pre pre replay (NativeTransferIssue.transaction signers src dst ctx n) =
      .main (final,events)) :
    Aligned owner keys hash final (inFlight s src dst n) ∧
    PublicBalances final (inFlight s src dst n) ∧
    Step (grants ctx src) (Settlement.PublicationInventory.project s)
      (.transfer .deferred (.public src) (.hidden dst) n.val)
      (Settlement.PublicationInventory.project (inFlight s src dst n)) ∧
    final.leaves[pre.leaves.length]? = some (NativeTransferIssue.publication src dst n).commitment ∧
    final.publications[pre.publications.length]? = some (pre.leaves.length,NativeTransferIssue.publication src dst n) := by
  obtain ⟨auth,enough,_,_,applied⟩ := NativeTransferIssue.accepted_iff.mp accepted
  have decode : PublicationAlignment.classify owner (NativeTransferIssue.publication src dst n).commitment =
      some (credit src dst n) := by
    simpa only [sender,recipient] using PublicationAlignment.classify_native owner src dst n none
  have tracks := PublicationAlignment.after_issue prior applied rfl rfl decode (remaining s src n)
  have existsAt := PublicationIdentity.applied_publication (j := 0) (p := NativeTransferIssue.publication src dst n)
    applied (by rfl)
  have enough' : n.val ≤ s.funds (.public src) := by rwa [balances src]
  refine ⟨tracks,?_,LEE.Settlement.PublicationInventory.settle_defer
    (grant := grants ctx src) (c := credit src dst n) prior.valid ⟨rfl,auth⟩ (funded enough'),
    existsAt.2,existsAt.1⟩
  intro a
  rw [NativeTransferIssue.public_after applied]
  change (remaining s src n) (.public a) = _
  by_cases same : a = src
  · subst a
    simp [remaining,Finsupp.coe_update,balances src]
  · simp [remaining,Finsupp.coe_update,same,balances a]

/-- A public transfer followed by a private-root claim of its newly allocated
physical position. The witness supplies neither a trusted payload nor a
trusted payout. Membership, execution and settlement determine both.
The rank of the new occurrence is the old number of native slots.
-/
theorem issue_then_claim {owner keys hash pre s rootOf issueReplay signers src dst ctx n sent issueEvents}
    {w : NativeClaimJournal.Witness SpendBinding.Digest} {rootId dummyId rr rc j validation claimReplay final claimEvents}
    (prior : Aligned owner keys hash pre s) (balances : PublicBalances pre s)
    (sender : owner src = .public src) (recipient : owner dst = .hidden dst)
    (issue : settle rootOf pre pre issueReplay (NativeTransferIssue.transaction signers src dst ctx n) =
      .main (sent,issueEvents))
    (position : w.position = pre.leaves.length)
    (account : SpendBinding.Admitted SpendBinding.symbolic sent.leaves w.account)
    (message : SpendBinding.Admitted SpendBinding.symbolic sent.leaves w.message)
    (initialCell : NativeCreditWire.readBalance w.receiver.predecessor.data = some (s.funds (.hidden dst)))
    (prepared : NativeClaimJournal.prepare SpendBinding.symbolic keys hash rootId dummyId w rr rc = some j)
    (receipt : settle rootOf validation sent claimReplay (NativeClaimJournal.transaction j) = .main (final,claimEvents)) :
    let mid := inFlight s src dst n
    let paid := NativePublicationClaim.post mid w.position src dst n
    let start := Settlement.PublicationInventory.project s
    let finish := Settlement.PublicationInventory.project paid
    Settlement.Value.Run (grants ctx src) start
      [.transfer .deferred (.public src) (.hidden dst) n.val,.claim start.slots.length] finish ∧
    Settlement.Value.total (Settlement.PublicationInventory.project mid) = Settlement.Value.total start ∧
    Settlement.Value.total finish = Settlement.Value.total start ∧
    PublicBalances final paid ∧
    w.successor (s.funds (.hidden dst) + n.val) ∈ final.leaves ∧
    NativePublicationClaim.Claimed owner keys hash w src dst n none mid sent final claimEvents := by
  obtain ⟨aligned,publicMid,debit,occurrence,_⟩ := issue_refines prior balances sender recipient issue
  let mid := inFlight s src dst n
  have untouched : mid.funds (.hidden dst) = s.funds (.hidden dst) := by
    simp [mid,inFlight,Settlement.PublicationInventory.defer,remaining,Finsupp.coe_update]
  rw [← position] at occurrence
  have claim := NativePublicationClaim.accepted_claim (rho := none) n aligned sender recipient occurrence
    account message (initialCell.trans (congrArg some untouched.symm)) prepared receipt
  have localized := Settlement.PublicationInventory.locate_defer s (remaining s src n) (credit src dst n)
  have sameIndex : w.position = s.layout.length := by simpa [prior.layout] using position
  have atRank : Settlement.PublicationInventory.rank mid.layout w.position =
      (Settlement.PublicationInventory.project s).slots.length := by
    rw [sameIndex]
    exact (Settlement.PublicationInventory.locate_iff.mp localized).2
  have payout := claim.step (grants ctx src)
  change Step _ _ (.claim (Settlement.PublicationInventory.rank mid.layout w.position)) _ at payout
  rw [atRank] at payout
  have net : Settlement.Value.Run _ _ [_ , _] _ := .cons debit (.cons payout .nil)
  dsimp only
  refine ⟨net,?_,?_,?_,?_,claim⟩
  · simpa [Settlement.Value.outflow] using debit.conserves
  · simpa [Settlement.Value.exported,Settlement.Value.outflow] using net.conserves
  · intro addr
    have same : publicBalance final addr = publicBalance sent addr := by
      simp only [publicBalance,claim.publicAccounts]
    rw [same]
    simpa [NativePublicationClaim.post,Settlement.PublicationInventory.addGaps,
      Settlement.PublicationInventory.redeem,Finsupp.single_apply] using publicMid addr
  · simpa only [← untouched] using claim.successor

end LEE.V041.NativePublicationRefinement
