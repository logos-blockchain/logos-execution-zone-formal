import MixedNativeRefinementExamples
import NativePublicationClaim

/-! After the overflow fixture's fee-only settlement, a separate transaction appends
a dummy note. A later private receiver reopens the fee successor at the five-leaf
root and one pending message at the two-leaf root. The older four-unit account
also has a valid Merkle proof, but its nullifier was already consumed by the fee. -/
set_option autoImplicit false
namespace LEE.V041.PrivateAccountHistory.Examples
open MixedNative.Examples (payer head rootOf rootId keys hash dummyId publication gap predecessor early late)
open MixedNativeRefinement.Examples (batch owner three fallback_has_fresh_successor)
open SpendBinding (Digest Commitment Account symbolic)
open NativeCreditWire (limit balanceCell)
open Settlement.PublicationInventory (addGaps)
open Settlement (Outcome)
open Settlement.Value (Op)

private noncomputable def x := batch limit
private def fb := MixedNative.Examples.finalHead limit
private noncomputable def atFee : Snapshot := x.after fb x.feeState
private def feeOps := Settlement.PrivateValue.fallbackOps (MixedNativeRefinement.terms 9 MixedNative.Examples.terms)
private def tags : List (Outcome SettlementAtomicity.Fault (List (Op Nat))) :=
  [.reverted .creditOverflow feeOps]

private abbrev Chain := History x.owner keys hash payer x.authorized rootOf x.before

private theorem fee_history : Chain tags atFee :=
  x.append_fallback .start (rank := MixedNative.Examples.rank) MixedNative.Examples.fallback_receipt.1
    (fallback_has_fresh_successor _)

private def noise : SettlementAtomicity.Tx := {journal := {notes := [.dummy 88]}}
private def noiseDiff : SettlementAtomicity.Diff := {notes := [.dummy 88]}
private def replay := SettlementAtomicity.nativeCredit limit
private def settled (l : SettlementAtomicity.Ledger) (tx : SettlementAtomicity.Tx) :=
  SettlementAtomicity.settle rootOf l l replay tx
private def middle := SettlementAtomicity.durable fb (settled fb noise)
private noncomputable def intervening : Snapshot := ⟨middle,addGaps atFee.inventory 1,atFee.version⟩

private theorem noise_history : Chain (tags ++ [.main []]) intervening := by
  apply History.main (d := noiseDiff) (events := []) (validation := fb) (replay := replay) (tx := noise) fee_history rfl
  refine ⟨SettlementAtomicity.apply_ok_iff.mp ?_,.unrelated ?_ ?_ rfl,
    ⟨rfl,fun _ h => h,fun _ h => .inl h⟩,?_⟩
  · rfl
  · intro u; simp [noiseDiff,SettlementAtomicity.logSuffix]
  · simp [noiseDiff]
  · change Settlement.Value.Run _ _ [] (Settlement.PublicationInventory.project (addGaps atFee.inventory 1))
    rw [Settlement.PublicationInventory.project_addGaps]
    exact .nil

private theorem base : Invariant x.owner keys hash payer x.before := ⟨x.represented,x.aligned⟩

private def account₂ : Account := ⟨41,balanceCell 2⟩
private def feeLeaf : Commitment := .account payer account₂
private def rootFive : Digest :=
  .node late (.node (.node (.leaf feeLeaf) .empty) (.node .empty .empty))
private def later : NativeClaimJournal.Witness Digest :=
  ⟨.update payer account₂ 4 [.empty,.node .empty .empty,late],42,publication.body,none,1,[.leaf predecessor],34⟩
private def j : SettlementAtomicity.Journal :=
  (NativeClaimJournal.prepare symbolic keys hash rootId dummyId later true false).getD {}
private def tx := NativeClaimJournal.transaction j
private def d : SettlementAtomicity.Diff := {spends := j.spends,notes := j.notes}
private def last := SettlementAtomicity.durable middle (settled middle tx)

private theorem account_proof : SpendBinding.Admitted symbolic middle.leaves later.account :=
  ⟨rootFive,rfl,[predecessor,publication.commitment,gap,publication.commitment,feeLeaf],
    [.dummy 88],3,rfl,by decide,rfl⟩

private theorem old_proof : SpendBinding.Admitted symbolic middle.leaves (.account MixedNative.Examples.w.receiver) :=
  ⟨early,rfl,[predecessor,publication.commitment],[gap,publication.commitment,feeLeaf,.dummy 88],
    1,rfl,by decide,rfl⟩

private theorem message_proof : SpendBinding.Admitted symbolic middle.leaves later.message :=
  ⟨early,rfl,[predecessor,publication.commitment],[gap,publication.commitment,feeLeaf,.dummy 88],
    1,rfl,by decide,rfl⟩

private theorem later_cell : NativeCreditWire.readBalance later.receiver.predecessor.data =
    some (intervening.inventory.funds (.hidden payer)) :=
  noise_history.balance_of_selected base (d := d) (row := (4010,5)) rfl account_proof rfl
    (by change (4010,5) ∈ [(111,2),(4010,5)]; decide) rfl

/-- The later root takes its payer input from the fallback, despite the intervening
receipt. One old message is redeemed into the two-unit account and the other stays pending. -/
theorem historical_claim_after_fallback :
    let result := NativePublicationClaim.post intervening.inventory 1 3 payer three
    settled middle tx = .main (last,[]) ∧
    last.spent = [111,4010,1010,2010] ∧
    last.leaves = middle.leaves ++ [.account payer ⟨42,balanceCell 5⟩,.dummy 145] ∧
    Settlement.Value.Step x.authorized (Settlement.PublicationInventory.project intervening.inventory)
      (.claim 0) (Settlement.PublicationInventory.project result) ∧
    (Settlement.PublicationInventory.project result).slots = [none,some ⟨.public 3,.hidden 9,3⟩] := by
  have applied : settled middle tx = .main (last,[]) := rfl
  have paid := NativePublicationClaim.accepted_claim three (noise_history.invariant base).layout
    (src := 3) (dst := payer) (w := later) (rho := none) (by rfl) (by rfl)
    rfl account_proof message_proof later_cell
    (rootId := rootId) (dummyId := dummyId) (rr := true) (rc := false)
    (j := j) (by rfl) applied
  exact ⟨applied,rfl,rfl,paid.step _,rfl⟩

/-- Altering only the private predecessor keeps both Merkle paths valid. Its fresh
account row now fails, while the historical message row still succeeds. -/
theorem old_account_rejected_despite_merkle_membership :
    SpendBinding.Admitted symbolic middle.leaves (.account MixedNative.Examples.w.receiver) ∧
    SpendBinding.Admitted symbolic middle.leaves later.message ∧
    SettlementAtomicity.preflight middle {spends := [(111,2),(1010,2)]} = some (.spentNullifier 1010) ∧
    SettlementAtomicity.preflight middle d = none :=
  ⟨old_proof,message_proof,rfl,rfl⟩

private noncomputable def redeemed := NativePublicationClaim.post intervening.inventory 1 3 payer three
private noncomputable def next : Snapshot :=
  ⟨last,redeemed,nativeVersion 42 (redeemed.funds (.hidden payer))⟩

private theorem five : redeemed.funds (.hidden payer) = 5 := by
  have prev : 2 = intervening.inventory.funds (.hidden payer) :=
    Option.some.inj ((show NativeCreditWire.readBalance later.receiver.predecessor.data = some 2 from rfl).symm.trans later_cell)
  change ((intervening.inventory.funds + Finsupp.single (.hidden payer) 3 : Settlement.Value.Funds Nat) (.hidden payer)) = 5
  simp [← prev]

private theorem later_history : Chain ((tags ++ [.main []]) ++ [.main [.claim 0]]) next := by
  have current : intervening.version = account₂ :=
    ((noise_history.invariant base).account.predecessor_of_admitted (w := later.receiver) rfl account_proof
      (by change 4010 ∉ [1010,2010]; decide)).symm
  apply History.main (d := d) (events := []) (validation := middle) (replay := replay) (tx := tx) noise_history rfl
  constructor
  · exact SettlementAtomicity.apply_ok_iff.mp rfl
  · apply AccountEffect.advance
    · change redeemed.funds (.hidden payer) ≤ limit
      rw [five]; decide
    · rw [current]; change 4010 ∈ [111,4010]; decide
    · change Commitment.account payer (nativeVersion 42 (redeemed.funds (.hidden payer))) ∈ _
      rw [five]; exact List.mem_cons_self ..
    · intro u occurs
      change Commitment.account payer u ∈ [.account payer (nativeVersion 42 5),.dummy 145] at occurs
      change u = nativeVersion 42 (redeemed.funds (.hidden payer))
      simpa [five] using occurs
    · change FreshOutput keys hash payer middle d (nativeVersion 42 (redeemed.funds (.hidden payer)))
      rw [five]; change 5010 ∉ [1010,2010] ∧ 5010 ∉ [111,4010]; decide
  · refine ⟨rfl,fun _ => Finset.mem_insert_of_mem,?_⟩
    intro p used
    change p ∈ insert 1 intervening.inventory.spent at used
    rcases Finset.mem_insert.mp used with rfl | old
    · exact .inr ⟨publication,⟨.public 3,.hidden 9,3⟩,(111,2),rfl,rfl,List.mem_cons_self ..,rfl⟩
    · exact .inl old
  · exact .cons historical_claim_after_fallback.2.2.2.1 .nil

/-- Retrying the already successful historical journal uses the old validation
head and the new application head. Only the rejection receipt is appended. -/
theorem combined_receipts :
    let receipts := ((tags ++ [.main []]) ++ [.main [.claim 0]]) ++ [.rejected (.spentNullifier 111)]
    Chain receipts next ∧ Invariant x.owner keys hash payer next ∧
    next.inventory.layout[3]? = some (some ⟨.public 3,.hidden 9,3⟩) ∧ 3 ∉ next.inventory.spent := by
  have retry : SettlementAtomicity.settle rootOf middle last replay tx = .rejected (.spentNullifier 111) := rfl
  have history := History.reject later_history retry
  refine ⟨history,history.invariant base,?_⟩
  exact history.available_at base (pub := publication) rfl rfl (by change 113 ∉ [111,4010,1010,2010]; decide)

/-- Bootstrap the representation from a genuinely empty private history. A dummy
receipt supplies a known root, then an admitted init spends the implicit empty
version and publishes a distinct zero-balance account version. -/
private noncomputable def genesisState : Snapshot := initial 0
private def anchored := SettlementAtomicity.durable {} (settled {} noise)
private noncomputable def firstHead : Snapshot := ⟨anchored,addGaps genesisState.inventory 1,{}⟩
private def initTx : SettlementAtomicity.Tx :=
  {journal := {spends := [(2010,1)],notes := [.account payer (nativeVersion 100 0)]}}
private def initializeDiff : SettlementAtomicity.Diff :=
  {spends := [(2010,1)],notes := [.account payer (nativeVersion 100 0)]}
private def active := SettlementAtomicity.durable anchored (settled anchored initTx)
private noncomputable def activeHead : Snapshot := ⟨active,addGaps firstHead.inventory 1,nativeVersion 100 0⟩

theorem from_empty_private_history :
    let all : List (Outcome SettlementAtomicity.Fault (List (Op Nat))) := [.main [],.main []]
    History owner keys hash payer (fun _ => False) rootOf genesisState all activeHead ∧
    Invariant owner keys hash payer activeHead ∧
    SpendBinding.Admitted symbolic anchored.leaves (.account (.init payer (.leaf (.dummy 88)))) ∧
    active.spent = [2010] ∧ nf keys hash payer activeHead.version ∉ active.spent := by
  let H := History owner keys hash payer (fun _ => False) rootOf genesisState
  have genesisHistory : H [] genesisState := .start
  have once : H [.main []] firstHead := by
    apply History.main (validation := genesisState.ledger) (replay := replay) (tx := noise) (d := noiseDiff)
      (events := []) genesisHistory rfl
    refine ⟨SettlementAtomicity.apply_ok_iff.mp rfl,.unrelated ?_ (by simp [noiseDiff]) rfl,
      ⟨rfl,fun _ h => h,fun _ h => .inl h⟩,?_⟩
    · intro u; simp [noiseDiff,SettlementAtomicity.logSuffix]
    · change Settlement.Value.Run _ _ [] (Settlement.PublicationInventory.project (addGaps genesisState.inventory 1))
      rw [Settlement.PublicationInventory.project_addGaps]; exact .nil
  have twice : H [.main [],.main []] activeHead := by
    apply History.main (validation := anchored) (replay := replay) (tx := initTx) (d := initializeDiff)
      (events := []) once rfl
    constructor
    · exact SettlementAtomicity.apply_ok_iff.mp rfl
    · apply AccountEffect.advance 100
      · exact Nat.zero_le _
      · exact List.mem_cons_self ..
      · exact List.mem_cons_self ..
      · intro u mem
        change Commitment.account payer u ∈ [.account payer (nativeVersion 100 0)] at mem
        simpa using mem
      · change 5010 ∉ ([] : List Nat) ∧ 5010 ∉ [2010]; decide
    · exact ⟨rfl,fun _ h => h,fun _ h => .inl h⟩
    · change Settlement.Value.Run _ _ [] (Settlement.PublicationInventory.project (addGaps firstHead.inventory 1))
      rw [Settlement.PublicationInventory.project_addGaps]; exact .nil
  have valid := twice.from_initial rfl
  exact ⟨twice,valid,⟨[.dummy 88],[],0,rfl,by decide,rfl⟩,rfl,valid.account.available⟩

end LEE.V041.PrivateAccountHistory.Examples
