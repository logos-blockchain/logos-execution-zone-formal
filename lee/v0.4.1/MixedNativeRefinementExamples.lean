import MixedNativeExamples
import MixedNativeRefinement

/-! Concrete main and fee-fallback native inventories. Both branches start with two
separately authenticated three-unit occurrences, four private units and six units
in fee custody. An earlier initialization already consumed the empty account version. -/
set_option autoImplicit false
namespace LEE.V041.MixedNativeRefinement.Examples
open MixedNative.Examples (payer oldAccount w plan head rank rootOf rootId keys hash dummyId
  publication predecessor gap early late)
open SpendBinding (symbolic)
open Settlement.Value (Holding)
open Settlement.PublicationInventory (State)
open PrivateAccountHistory (Represented FreshOutput nf nativeVersion)

def owner (a : Nat) : Holding Nat :=
  if a = 9 then .hidden 9 else if a = 30 then .feeInbox else .public a

def three : NativeCreditWire.Amount := ⟨3,by decide⟩

noncomputable def inventory (business : Nat) : State Nat :=
  ⟨Finsupp.single (.hidden 9) 4 + Finsupp.single (.public 20) business + Finsupp.single .feeInbox 6,
   [none,some ⟨.public 3,.hidden 9,3⟩,none,some ⟨.public 3,.hidden 9,3⟩],∅⟩

private theorem openings (b : Nat) :
    SpendBinding.Admitted symbolic (head b).leaves (.account w.receiver) ∧
    SpendBinding.Admitted symbolic (head b).leaves w.first.action ∧
    SpendBinding.Admitted symbolic (head b).leaves w.second.action := by
  have first : SpendBinding.KnownRoot symbolic (head b).leaves early :=
    ⟨[predecessor,publication.commitment],[gap,publication.commitment],1,rfl,by decide,rfl⟩
  have second : SpendBinding.KnownRoot symbolic (head b).leaves late :=
    ⟨(head b).leaves,[],2,rfl,by change 4 ≤ 4; decide,rfl⟩
  exact ⟨⟨early,rfl,first⟩,⟨early,rfl,first⟩,⟨late,rfl,second⟩⟩

private theorem prior (b : Nat) : Represented keys hash payer (head b) (inventory b) oldAccount := by
  refine ⟨.inr (List.mem_cons_self ..),?_,?_,?_⟩
  · change 1010 ∉ [2010]; decide
  · change NativeCreditWire.readBalance (NativeCreditWire.balanceCell 4) = _
    rw [NativeCreditWire.read_balance (by decide)]
    simp [inventory,payer]
  · intro u historical different
    rcases historical with rfl | used
    · change 2010 ∈ [2010]; decide
    · change SpendBinding.Commitment.account payer u ∈
        [.account payer oldAccount,.clear publication.body,.dummy 66,.clear publication.body] at used
      simp [different] at used

private theorem public (b : Nat) : PublicBalances 30 (head b) (inventory b) := by
  constructor
  · intro a
    by_cases inbox : a = 30
    · subst a; simp [inventory,SettlementNativeFee.publicBalance,head,MixedNative.Examples.terms]
    · by_cases business : a = 20
      · subst a; simp [inventory,SettlementNativeFee.publicBalance,head,MixedNative.Examples.terms]
      · simp [inventory,SettlementNativeFee.publicBalance,head,MixedNative.Examples.terms,
          Finsupp.single_apply,business,inbox,Ne.symm business]
  · simp [inventory]

noncomputable def batch (b : Nat) : Batch where
  owner := owner
  keys := keys
  hash := hash
  rootId := rootId
  dummyId := dummyId
  live := head b
  initial := inventory b
  version := oldAccount
  w := w
  request := MixedNative.Examples.terms
  p := plan
  src₁ := 3
  src₂ := 3
  n₁ := three
  n₂ := three
  privateOwner := rfl
  firstBody := rfl
  secondBody := rfl
  account := (openings b).1
  first := (openings b).2.1
  second := (openings b).2.2
  prepared := MixedNative.Examples.prepared
  aligned := ⟨rfl,by intro p h; simp [inventory] at h,by intro p h; simp [inventory] at h⟩
  represented := prior b
  publicBalances := public b

private theorem payer_initial (b : Nat) : (batch b).startBalance = 4 := by
  change (inventory b).funds (.hidden 9) = 4
  simp [inventory]

theorem main_has_fresh_successor (b : Nat) :
    FreshOutput keys hash payer (head b) (MixedNative.mainDiff (head b) rank plan)
      (nativeVersion plan.nextNonce ((batch b).mainState.funds (.hidden payer))) := by
  have balance : (batch b).mainState.funds (.hidden payer) = 1 := by
    change (Settlement.PrivateValue.main (batch b).initial (batch b).t (batch b).a (batch b).b).funds (.hidden (batch b).t.payer) = 1
    rw [Settlement.PrivateValue.main_payer (batch b).initial (batch b).t (batch b).a (batch b).b]
    change (batch b).startBalance + 3 + 3 - 7 - 2 = 1
    rw [payer_initial]
  rw [balance]
  change 3010 ∉ [2010] ∧ 3010 ∉ [111,113,1010]
  decide

theorem fallback_has_fresh_successor (b : Nat) :
    FreshOutput keys hash payer (head b) (MixedNative.fallbackDiff (head b) plan)
      (nativeVersion plan.nextNonce ((batch b).feeState.funds (.hidden payer))) := by
  have balance : (batch b).feeState.funds (.hidden payer) = 2 := by
    change (Settlement.PrivateValue.fallback (batch b).initial (batch b).t).funds (.hidden (batch b).t.payer) = 2
    rw [Settlement.PrivateValue.fallback_payer (batch b).initial (batch b).t]
    change (batch b).startBalance - 2 = 2
    rw [payer_initial]
  rw [balance]
  change 4010 ∉ [2010] ∧ 4010 ∉ [1010]
  decide

private theorem initial_total (b : Nat) :
    Settlement.Value.total (Settlement.PublicationInventory.project (inventory b)) = b + 16 := by
  change Settlement.Value.balances
    (Finsupp.single (.hidden 9) 4 + Finsupp.single (.public 20) b + Finsupp.single .feeInbox 6) +
    Settlement.Value.pending [some ⟨.public 3,.hidden 9,3⟩,some ⟨.public 3,.hidden 9,3⟩] = b + 16
  simp [Settlement.Value.pending]
  omega

/-- Both superseded account versions are spent, both occurrences are tombstones, and
the five initial public units and two incoming occurrences are counted exactly once. -/
theorem main_inventory :
    let x := batch 5
    let f := MixedNative.Examples.finalHead 5
    Represented keys hash payer f x.mainState (x.after f x.mainState).version ∧
    (Settlement.PublicationInventory.project x.mainState).slots = [none,none] ∧
    Settlement.Value.total (Settlement.PublicationInventory.project x.mainState) = 21 ∧
    x.mainState.funds (.public 20) = 12 ∧ x.mainState.funds .feeInbox = 8 := by
  let x := batch 5
  have proof := x.main_refines (root := rootOf) (rank := rank) MixedNative.Examples.main_receipt.1
  refine ⟨proof.account (main_has_fresh_successor 5),rfl,proof.conserved.trans (initial_total 5),?_,?_⟩
  · exact (proof.publicBalances.1 20).trans rfl
  · exact (proof.publicBalances.1 30).trans rfl

/-- The reserve is paid from the four-unit original note. Neither incoming
occurrence is consumed. The fee inbox has a single eight-unit holding. -/
theorem fallback_inventory :
    let x := batch NativeCreditWire.limit
    let f := MixedNative.Examples.finalHead NativeCreditWire.limit
    Represented keys hash payer f x.feeState (x.after f x.feeState).version ∧
    (Settlement.PublicationInventory.project x.feeState).slots =
      [some ⟨.public 3,.hidden 9,3⟩,some ⟨.public 3,.hidden 9,3⟩] ∧
    Settlement.Value.total (Settlement.PublicationInventory.project x.feeState) = NativeCreditWire.limit + 16 ∧
    x.feeState.funds .feeInbox = 8 ∧ x.feeState.funds (.public 30) = 0 := by
  let x := batch NativeCreditWire.limit
  have proof := x.fallback_refines (root := rootOf) (rank := rank) MixedNative.Examples.fallback_receipt.1
  refine ⟨proof.account (fallback_has_fresh_successor _),rfl,proof.conserved.trans (initial_total _),
    (proof.publicBalances.1 30).trans rfl,proof.publicBalances.2⟩

/-- Deleting the one historical account nullifier from this checkpoint would let
both the empty init and the four-unit account appear live. No version represents it. -/
theorem omitting_empty_spend_breaks_checkpoint (b : Nat) :
    ¬ ∃ v, Represented keys hash payer {head b with spent := []} (inventory b) v := by
  rintro ⟨v,rep⟩
  have eq := PrivateAccountHistory.no_two_fresh_versions (u := {}) (w := oldAccount) rep
    (.inl rfl) (by simp) (.inr (List.mem_cons_self ..)) (by simp)
  have different : ({} : SpendBinding.Account) ≠ oldAccount := by decide
  exact different eq

end LEE.V041.MixedNativeRefinement.Examples
