import MixedNativeSettlement
import MixedNativeRefinementPublic

/-! A common-head mixed settlement refines an independent sequence of native inventory steps.
Historical Merkle openings select both incoming amounts and the payer version. Symbolic hashes
authenticate membership. The successor's future spendability requires a fresh next nullifier. -/
set_option autoImplicit false
namespace LEE.V041.MixedNativeRefinement
open SpendBinding (Digest Preimage Commitment Account Admitted symbolic)
open SettlementAtomicity (Applied Diff logSuffix)
open Settlement.Value (Holding Op Run)
open Settlement.PublicationInventory (State project)
open MixedNative (Witness Terms Prepared Head)
open PrivateAccountHistory (Represented FreshOutput AccountEffect nativeVersion)
open Settlement.PrivateValue (main fallback mainOps fallbackOps Available)

/-- Inputs and authenticated openings for the native fragment. An inventory may contain other
accounts and arbitrary older pending credits. No equality about the decoded input balance or
the output of settlement is supplied by the caller. -/
structure Batch where
  owner : Nat → Holding Nat
  keys : Nat → Nat
  hash : Preimage → Nat
  rootId : Digest → Nat
  dummyId : Nat → Nat → Nat
  live : Head
  initial : State Nat
  version : Account
  w : Witness Digest
  request : Terms
  p : Prepared
  src₁ : Nat
  src₂ : Nat
  n₁ : NativeCreditWire.Amount
  n₂ : NativeCreditWire.Amount
  privateOwner : owner w.receiver.owner = .hidden w.receiver.owner
  firstBody : w.first.body = NativeCreditWire.body src₁ w.receiver.owner n₁.val
  secondBody : w.second.body = NativeCreditWire.body src₂ w.receiver.owner n₂.val
  account : Admitted symbolic live.leaves (.account w.receiver)
  first : Admitted symbolic live.leaves w.first.action
  second : Admitted symbolic live.leaves w.second.action
  prepared : MixedNative.prepare symbolic keys hash rootId dummyId w request = some p
  aligned : PublicationAlignment.Aligned owner keys hash live initial
  represented : Represented keys hash w.receiver.owner live initial version
  publicBalances : PublicBalances request.inbox live initial

namespace Batch
variable (x : Batch)
abbrev payer := x.w.receiver.owner
abbrev t := terms x.payer x.request
abbrev a := input x.owner x.src₁ x.w.first.position x.n₁
abbrev b := input x.owner x.src₂ x.w.second.position x.n₂
def authorized (h : Holding Nat) : Prop := h = .hidden x.payer ∧ x.w.authorized = true ∧ x.w.rootMarked = true
abbrev startBalance := x.initial.funds (.hidden x.payer)

private theorem admitted {root rank} (accepted : (MixedNative.run root x.live x.live rank x.p).value?.isSome = true) :
    MixedNative.admission x.live rank x.p = none := by
  cases claim : MixedNative.admission x.live rank x.p with
  | none => rfl
  | some e =>
    simp [MixedNative.run,SettlementAtomicity.settle,SettlementAtomicity.select,SettlementAtomicity.selectResult,MixedNative.transaction,
      claim,SettlementAtomicity.applySelected,Settlement.Outcome.value?] at accepted

private theorem preflight {rank} (ok : MixedNative.admission x.live rank x.p = none) :
    SettlementAtomicity.preflight x.live (MixedNative.initialDiff rank x.p) = none := by
  unfold MixedNative.admission at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ok

private structure Verified (x : Batch) : Prop where
  owner : x.p.owner = x.payer
  authorized : x.authorized (.hidden x.payer)
  separated : x.request.recipient ≠ x.request.inbox
  payerRow : x.p.payerRow.1 = PrivateAccountHistory.nf x.keys x.hash x.payer x.version
  available₁ : Available x.initial x.t x.a
  available₂ : Available x.initial x.t x.b
  positions : x.a.position ≠ x.b.position
  room : x.startBalance + x.n₁.val + x.n₂.val ≤ NativeCreditWire.limit
  send : x.request.send.val ≤ x.startBalance + x.n₁.val + x.n₂.val
  reserve : x.request.reserve.val ≤ x.startBalance + x.n₁.val + x.n₂.val - x.request.send.val
  staged : x.p.st = MixedNative.staged x.payer x.request x.startBalance x.n₁.val x.n₂.val

private def firstLocation : Located x.owner x.keys x.hash x.live x.payer x.a x.p.firstRow :=
  locate x.n₁ x.privateOwner x.firstBody x.first (MixedNative.prepare_rows x.prepared).2.2.2.2.1
private def secondLocation : Located x.owner x.keys x.hash x.live x.payer x.b x.p.secondRow :=
  locate x.n₂ x.privateOwner x.secondBody x.second (MixedNative.prepare_rows x.prepared).2.2.2.2.2

private theorem verified {rank} (ok : MixedNative.admission x.live rank x.p = none) : Verified x := by
  obtain ⟨owner,_,ran,row,_,_⟩ := MixedNative.prepare_rows x.prepared
  obtain ⟨unique,unspent⟩ := SettlementAtomicity.preflight_spends (x.preflight ok)
  have perm := x.p.rows_perm
  have fresh (r) (hr : r ∈ [x.p.payerRow,x.p.firstRow,x.p.secondRow]) : r.1 ∉ x.live.spent :=
    (unspent r (perm.mem_iff.mpr hr)).1
  have nodup := (perm.map Prod.fst).nodup_iff.mp unique
  have ne : x.p.firstRow.1 ≠ x.p.secondRow.1 := by simpa using (List.nodup_cons.mp (List.nodup_cons.mp nodup).2).1
  have payerRow := row_nullifier row
  have free := fresh x.p.payerRow (by simp)
  rw [payerRow] at free
  have current := x.represented.predecessor_of_admitted rfl x.account free
  have bal := x.represented.balance_of_admitted rfl x.account free
  obtain ⟨auth,mark,_,_,diff,_,room,send,reserve,actual⟩ :=
    (MixedNative.private_run_iff x.n₁ x.n₂ bal x.firstBody x.secondBody).mp ran
  refine ⟨owner,⟨rfl,auth,mark⟩,diff,?_,x.firstLocation.available x.aligned rfl (fresh _ (by simp)),
    x.secondLocation.available x.aligned rfl (fresh _ (by simp)),
    x.firstLocation.separate x.secondLocation ne,room,send,reserve,actual⟩
  change x.p.payerRow.1 = x.hash (.update (.account x.payer x.version) (x.keys x.payer))
  rw [← current]
  exact payerRow

private theorem main_suffix (rank : Commitment → Nat) :
    (logSuffix (MixedNative.mainDiff x.live rank x.p)).Perm
    [x.p.successor x.p.st.afterFee,.dummy x.p.firstFiller,.dummy x.p.secondFiller] := by
  simpa [MixedNative.mainDiff,logSuffix] using x.p.notes_perm rank

private theorem main_gaps (rank : Commitment → Nat) :
    (logSuffix (MixedNative.mainDiff x.live rank x.p)).map (PublicationAlignment.classify x.owner) =
    List.replicate 3 none := by
  have perm := (x.main_suffix rank).map (PublicationAlignment.classify x.owner)
  apply List.eq_replicate_iff.mpr
  exact ⟨perm.length_eq,fun c mem => by
    simpa [MixedNative.Prepared.successor,PublicationAlignment.classify,PublicationIdentity.opening]
      using perm.mem_iff.mp mem⟩

private theorem fallback_gaps :
    (logSuffix (MixedNative.fallbackDiff x.live x.p)).map (PublicationAlignment.classify x.owner) =
    List.replicate 1 none := rfl

noncomputable abbrev mainState := main x.initial x.t x.a x.b
noncomputable abbrev feeState := fallback x.initial x.t

private theorem main_effect {rank} (v : Verified x)
    (fresh : FreshOutput x.keys x.hash x.payer x.live (MixedNative.mainDiff x.live rank x.p)
      (nativeVersion x.p.nextNonce (x.mainState.funds (.hidden x.payer)))) :
    AccountEffect x.keys x.hash x.payer x.live (MixedNative.mainDiff x.live rank x.p) x.initial x.mainState
      x.version (nativeVersion x.p.nextNonce (x.mainState.funds (.hidden x.payer))) := by
  have value : x.mainState.funds (.hidden x.payer) = x.p.st.afterFee := by
    rw [v.staged]
    exact Settlement.PrivateValue.main_payer ..
  have successor : x.p.successor x.p.st.afterFee =
      .account x.payer (nativeVersion x.p.nextNonce (x.mainState.funds (.hidden x.payer))) := by
    rw [value]; simp [MixedNative.Prepared.successor,nativeVersion,v.owner]
  have suffix := x.main_suffix rank
  rw [successor] at suffix
  apply AccountEffect.advance
  · rw [value,v.staged]
    exact (Nat.sub_le ..).trans ((Nat.sub_le ..).trans v.room)
  · rw [← v.payerRow]
    exact List.mem_map_of_mem (f := Prod.fst) (x.p.rows_perm.mem_iff.mpr (by simp))
  · exact suffix.mem_iff.mpr (by simp)
  · intro u mem
    simpa using suffix.mem_iff.mp mem
  · exact fresh

private theorem fallback_effect (v : Verified x)
    (fresh : FreshOutput x.keys x.hash x.payer x.live (MixedNative.fallbackDiff x.live x.p)
      (nativeVersion x.p.nextNonce (x.feeState.funds (.hidden x.payer)))) :
    AccountEffect x.keys x.hash x.payer x.live (MixedNative.fallbackDiff x.live x.p) x.initial x.feeState
      x.version (nativeVersion x.p.nextNonce (x.feeState.funds (.hidden x.payer))) := by
  have val : x.feeState.funds (.hidden x.payer) = x.startBalance - x.request.reserve.val :=
    Settlement.PrivateValue.fallback_payer x.initial x.t
  have note : x.p.successor (x.p.st.predecessor-x.p.st.fee.amount) =
      .account x.payer (nativeVersion x.p.nextNonce (x.feeState.funds (.hidden x.payer))) := by
    rw [val,v.staged]; simp [MixedNative.Prepared.successor,nativeVersion,MixedNative.staged,v.owner,terms]
  apply AccountEffect.advance
  · rw [val]; exact (Nat.sub_le ..).trans (by have := v.room; omega)
  · simp [MixedNative.fallbackDiff,v.payerRow]
  · simp [MixedNative.fallbackDiff,logSuffix,note]
  · intro u mem
    simpa [MixedNative.fallbackDiff,logSuffix,note] using mem
  · exact fresh

def before : PrivateAccountHistory.Snapshot := ⟨x.live,x.initial,x.version⟩
def after (final : Head) (s : State Nat) : PrivateAccountHistory.Snapshot :=
  ⟨final,s,nativeVersion x.p.nextNonce (s.funds (.hidden x.payer))⟩

/-- The concrete receipt and the independent native execution share one inventory. The next
nullifier's collision condition is needed only to use the resulting note in a later spend. -/
structure Refined (x : Batch) (root : List Commitment → Nat) (d : Diff) (final : Head)
    (events : List Nat) (s : State Nat) (ops : List (Op Nat)) : Prop where
  applied : Applied root x.live d final events
  execution : Run x.authorized (Settlement.PublicationInventory.project x.initial) ops (Settlement.PublicationInventory.project s)
  publicBalances : PublicBalances x.request.inbox final s
  slots : PrivateAccountHistory.LayoutDelta x.owner x.keys x.hash x.live d x.initial s
  update : FreshOutput x.keys x.hash x.payer x.live d (x.after final s).version →
    AccountEffect x.keys x.hash x.payer x.live d x.initial s x.version (x.after final s).version
  conserved : Settlement.Value.total (Settlement.PublicationInventory.project s) =
    Settlement.Value.total (Settlement.PublicationInventory.project x.initial)

theorem Refined.account {x : Batch} {root d f events s ops} (proof : Refined x root d f events s ops)
    (fresh : FreshOutput x.keys x.hash x.payer x.live d (x.after f s).version) :
    Represented x.keys x.hash x.payer f s (x.after f s).version :=
  (proof.update fresh).preserve x.represented proof.applied

theorem Refined.aligned {x : Batch} {root d f events s ops} (proof : Refined x root d f events s ops) :
    PublicationAlignment.Aligned x.owner x.keys x.hash f s := proof.slots.align x.aligned proof.applied

theorem Refined.movement {x : Batch} {root d f events s ops} (proof : Refined x root d f events s ops)
    (fresh : FreshOutput x.keys x.hash x.payer x.live d (x.after f s).version) :
    PrivateAccountHistory.Movement x.owner x.keys x.hash x.payer x.authorized root x.before (x.after f s) d events ops :=
  ⟨proof.applied,proof.update fresh,proof.slots,proof.execution⟩

/-- Two real authenticated occurrences finance one private-root send and one reserve.
Distinct physical positions and affordability follow from the receipt and the tracked version. -/
theorem main_refines {root rank final events} (ok : MixedNative.run root x.live x.live rank x.p = .main (final,events)) :
    Refined x root (MixedNative.mainDiff x.live rank x.p) final events x.mainState (mainOps x.initial x.t x.a x.b) := by
  have v := x.verified (x.admitted (by rw [ok]; rfl))
  have distinct : x.p.st.fee.recipient ≠ x.p.st.business.recipient := by rw [v.staged]; exact v.separated.symm
  obtain ⟨_,_,_,applied⟩ := (MixedNative.accepted_main_iff distinct).mp ok
  have real := Settlement.PrivateValue.main_run x.authorized x.initial x.t x.a x.b
    v.available₁ v.available₂ v.positions v.authorized v.send v.reserve
  refine ⟨applied,real,public_main x.publicBalances applied ?_ ?_ v.separated,
    main_delta x.firstLocation x.secondLocation ?_ ?_ (x.main_gaps rank),x.main_effect v,?_⟩
  · rw [v.staged]; rfl
  · rw [v.staged]; rfl
  · exact x.p.rows_perm.mem_iff.mpr (by simp)
  · exact x.p.rows_perm.mem_iff.mpr (by simp)
  · simpa [mainOps,Settlement.Value.exported,Settlement.Value.outflow] using real.conserves

/-- A chargeable recipient overflow selects the fee-only successor of the original payer. -/
theorem fallback_refines {root rank cause final events}
    (ok : MixedNative.run root x.live x.live rank x.p = .reverted cause (final,events)) :
    Refined x root (MixedNative.fallbackDiff x.live x.p) final events x.feeState (fallbackOps x.t) := by
  have v := x.verified (x.admitted (by rw [ok]; rfl))
  have distinct : x.p.st.fee.recipient ≠ x.p.st.business.recipient := by rw [v.staged]; exact v.separated.symm
  obtain ⟨_,_,_,funded,_,_,applied⟩ := (MixedNative.accepted_fallback_iff distinct).mp ok
  rw [v.staged] at funded
  have real := Settlement.PrivateValue.fallback_run x.authorized x.initial x.t v.authorized funded
  refine ⟨applied,real,public_fallback x.publicBalances applied ?_,fallback_delta x.fallback_gaps,
    x.fallback_effect v,?_⟩
  · rw [v.staged]; rfl
  · simpa [fallbackOps,Settlement.Value.exported,Settlement.Value.outflow] using real.conserves

/-- The same two occurrences remain available after a chargeable rollback. Their message
nullifiers are absent even though the payer's own predecessor spend has become durable. -/
theorem pending_after_fallback {root rank cause final events}
    (ok : MixedNative.run root x.live x.live rank x.p = .reverted cause (final,events)) :
    Available x.feeState x.t x.a ∧ Available x.feeState x.t x.b ∧
    x.p.firstRow.1 ∉ final.spent ∧ x.p.secondRow.1 ∉ final.spent := by
  have adm := x.admitted (by rw [ok]; rfl)
  have v := x.verified adm
  have survives (i) (old : Available x.initial x.t i) : Available x.feeState x.t i := by
    refine ⟨?_,old.2⟩
    change (x.initial.layout ++ List.replicate 1 none)[i.position]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old.1).choose]
    exact old.1
  obtain ⟨unique,free⟩ := SettlementAtomicity.preflight_spends (x.preflight adm)
  have excluded := (List.nodup_cons.mp ((x.p.rows_perm.map Prod.fst).nodup_iff.mp unique)).1
  have first := (free x.p.firstRow (x.p.rows_perm.mem_iff.mpr (by simp))).1
  have second := (free x.p.secondRow (x.p.rows_perm.mem_iff.mpr (by simp))).1
  refine ⟨survives _ v.available₁,survives _ v.available₂,?_⟩
  rw [(x.fallback_refines ok).applied.spent]
  simpa [MixedNative.fallbackDiff,first,second,ne_comm] using excluded

theorem append_main {root rank final events origin past}
    (prior : PrivateAccountHistory.History x.owner x.keys x.hash x.payer x.authorized root origin past x.before)
    (ok : MixedNative.run root x.live x.live rank x.p = .main (final,events))
    (fresh : FreshOutput x.keys x.hash x.payer x.live (MixedNative.mainDiff x.live rank x.p)
      (x.after final x.mainState).version) :
    PrivateAccountHistory.History x.owner x.keys x.hash x.payer x.authorized root origin
      (past ++ [.main (mainOps x.initial x.t x.a x.b)]) (x.after final x.mainState) := by
  have v := x.verified (x.admitted (by rw [ok]; rfl))
  exact .main prior (MixedNative.selected_main (by rw [v.staged]; exact v.separated.symm) ok)
    ((x.main_refines ok).movement fresh)

theorem append_fallback {root rank cause final events origin past}
    (prior : PrivateAccountHistory.History x.owner x.keys x.hash x.payer x.authorized root origin past x.before)
    (ok : MixedNative.run root x.live x.live rank x.p = .reverted cause (final,events))
    (fresh : FreshOutput x.keys x.hash x.payer x.live (MixedNative.fallbackDiff x.live x.p)
      (x.after final x.feeState).version) :
    PrivateAccountHistory.History x.owner x.keys x.hash x.payer x.authorized root origin
      (past ++ [.reverted cause (fallbackOps x.t)]) (x.after final x.feeState) := by
  have v := x.verified (x.admitted (by rw [ok]; rfl))
  exact .fallback prior (MixedNative.selected_fallback (by rw [v.staged]; exact v.separated.symm) ok)
    ((x.fallback_refines ok).movement fresh)

end Batch
end LEE.V041.MixedNativeRefinement
