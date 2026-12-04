import PublicationAlignment
import NativeClaimJournal

/-! # An applied private native claim refines one compact redemption

The historic message proof identifies the body and sealing randomness at
the issued position. The successful native receive identifies its canonical
recipient. The selected nullifier comes from the message proof, independently
of the ordering of both journal rows and both successor leaves.
-/
set_option autoImplicit false
namespace LEE.V041.NativePublicationClaim
open SpendBinding (symbolic Digest Preimage Commitment)
open SettlementAtomicity (Publication Diff)
open NativeCreditWire (Amount)
open NativeClaimJournal (Witness)
open LEE.Settlement.Value (Holding Step)
open LEE.Settlement.PublicationInventory (State redeem addGaps rank)
open PublicationAlignment (Aligned)

noncomputable def post (s : State Nat) (pos src dst : Nat) (amount : Amount) : State Nat :=
  addGaps (redeem s pos ⟨.public src,.hidden dst,amount.val⟩) 2

structure Claimed (owner : Nat → Holding Nat) (keys : Nat → Nat) (hash : Preimage → Nat)
    (w : Witness Digest) (src dst : Nat) (amount : Amount) (rho : Option Nat)
    (s : State Nat) (live final : SettlementAtomicity.Ledger) (events : List Nat) : Prop where
  body : w.body = NativeCreditWire.body src dst amount.val
  randomness : w.randomness = rho
  recipient : w.receiver.owner = dst
  capacity : s.funds (.hidden dst) + amount.val ≤ NativeCreditWire.limit
  successor : w.successor (s.funds (.hidden dst) + amount.val) ∈ final.leaves
  appended : ∃ order filler, final.leaves = live.leaves ++ NativeClaimJournal.pair order
    (w.successor (s.funds (.hidden dst) + amount.val)) (.dummy filler)
  nullifier : hash (w.message.preimage keys) ∈ final.spent
  fresh : hash (w.message.preimage keys) ∉ live.spent
  publicAccounts : final.accounts = live.accounts
  quiet : events = []
  aligned : Aligned owner keys hash final (post s w.position src dst amount)
  step : ∀ grant : Holding Nat → Prop, Step grant (LEE.Settlement.PublicationInventory.project s)
    (.claim (rank s.layout w.position))
    (LEE.Settlement.PublicationInventory.project (post s w.position src dst amount))

private theorem row_for {D : Type} {h : SpendBinding.Hashing D} {keys hash rootId leaves actions rows}
    (all : SettlementSpend.Opens h keys hash rootId leaves actions rows) {a} (member : a ∈ actions) :
    ∃ row ∈ rows, SettlementSpend.OpensRow h keys hash rootId leaves a row := by
  induction all with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_,List.mem_cons_self ..,head⟩
    · obtain ⟨row,hasRow,opened⟩ := ih later
      exact ⟨row,List.mem_cons_of_mem _ hasRow,opened⟩

/-- Actual private preparation and main application, on the admitted symbolic
branch, produce the recorded native claim and its full projected successor.
The witness need not be supplied with a canonical sender, recipient or sealing
randomness equality: these are conclusions of the matched occurrence and receive. -/
theorem accepted_claim {owner keys hash live s src dst rho} {w : Witness Digest}
    {rootId dummyId rr rc j rootOf validation replay final events} (amount : Amount)
    (prior : Aligned owner keys hash live s) (sourcePlacement : owner src = .public src)
    (destinationPlacement : owner dst = .hidden dst)
    (atLeaf : live.leaves[w.position]? = some (SpendBinding.publication (NativeCreditWire.body src dst amount.val) rho))
    (accountAdmitted : SpendBinding.Admitted symbolic live.leaves w.account)
    (messageAdmitted : SpendBinding.Admitted symbolic live.leaves w.message)
    (predecessor : NativeCreditWire.readBalance w.receiver.predecessor.data = some (s.funds (.hidden dst)))
    (prepared : NativeClaimJournal.prepare symbolic keys hash rootId dummyId w rr rc = some j)
    (applied : SettlementAtomicity.settle rootOf validation live replay (NativeClaimJournal.transaction j) =
      .main (final,events)) : Claimed owner keys hash w src dst amount rho s live final events := by
  let p : Publication := ⟨NativeCreditWire.body src dst amount.val,rho⟩
  have opening := PublicationIdentity.symbolic_message_at (p := p) messageAdmitted atLeaf
  have sameBody : w.body = NativeCreditWire.body src dst amount.val := congrArg Publication.body opening
  have sameRho : w.randomness = rho := congrArg Publication.randomness opening
  obtain ⟨_,_,_,_,_,_,_,received,_⟩ := NativeClaimJournal.prepare_iff.mp prepared
  have target := NativeCreditWire.receive_target received
  rw [sameBody] at target
  have recipient : w.receiver.owner = dst := (congrArg Prod.fst target).symm
  have canonical : w.body = NativeCreditWire.body src w.receiver.owner amount.val := recipient.symm ▸ sameBody
  obtain ⟨cap,_,successor,recorded,fresh,leaves,_,quiet⟩ :=
    NativeClaimJournal.applied_main_claim amount canonical predecessor prepared applied
  obtain ⟨_,ar,mr,_,_,journal⟩ := (NativeClaimJournal.prepare_body_iff amount canonical predecessor).mp prepared
  have appended : final.leaves = live.leaves ++ NativeClaimJournal.pair rc
      (w.successor (s.funds (.hidden dst) + amount.val)) (.dummy (dummyId (hash (w.message.preimage keys)) w.fillerSeed)) := by
    rw [leaves,journal]
    rfl
  have all := NativeClaimJournal.prepared_opens prepared accountAdmitted messageAdmitted
  obtain ⟨row,selected,opened⟩ := row_for all (a := w.message) (by
    cases rr <;> simp [NativeClaimJournal.Witness.actions,NativeClaimJournal.pair])
  have binding : row.1 = hash (.message (keys p.body.to.1) p.commitment w.position) := by
    have eq := PublicationAlignment.opened_binding (p := ⟨w.body,w.randomness⟩) opened
    rwa [opening] at eq
  have native : PublicationAlignment.classify owner p.commitment = some ⟨.public src,.hidden dst,amount.val⟩ := by
    simpa only [sourcePlacement,destinationPlacement] using
      PublicationAlignment.classify_native owner src dst amount rho
  let diff : Diff := {notes := j.notes, spends := j.spends}
  have gaps : (SettlementAtomicity.logSuffix diff).map (PublicationAlignment.classify owner) = List.replicate 2 none := by
    dsimp [diff]
    rw [journal]
    cases rc <;> rfl
  have picked := NativeClaimJournal.selected_prepared prepared validation replay
  unfold SettlementAtomicity.settle at applied
  rw [picked] at applied
  cases SettlementAtomicity.application_iff.mp applied with
  | main effect =>
    have facts (grant : Holding Nat → Prop) := PublicationAlignment.after_claim (grant := grant)
      prior (d := diff) effect atLeaf native selected binding gaps
    have accounts : final.accounts = live.accounts := funext fun a => effect.accounts a
    exact ⟨sameBody,sameRho,recipient,cap,successor,⟨rc,_,appended⟩,recorded,fresh,accounts,quiet,
      (facts (fun _ => False)).1,fun grant => (facts grant).2⟩

/-- Every live head that already contains this message nullifier rejects a
retry of the prepared journal. Either journal order may cause another
failed preflight check to be reported first. -/
theorem retry_rejected {D : Type} {h : SpendBinding.Hashing D} {keys hash rootId dummyId}
    {w : Witness D} {rr rc j r validation live replay}
    (prepared : NativeClaimJournal.prepare h keys hash rootId dummyId w rr rc = some j)
    (spent : hash (w.message.preimage keys) ∈ live.spent) :
    ∃ e, SettlementAtomicity.settle r validation live replay (NativeClaimJournal.transaction j) = .rejected e := by
  let d : Diff := {notes := j.notes,spends := j.spends}
  have picked := NativeClaimJournal.selected_prepared prepared validation replay
  obtain ⟨ar,mr,_,after,_,_,_,_,built⟩ := NativeClaimJournal.prepare_iff.mp prepared
  have selected : (hash (w.message.preimage keys),rootId mr) ∈ d.spends := by
    change _ ∈ j.spends
    rw [built]
    cases rr <;> simp [NativeClaimJournal.journal,NativeClaimJournal.pair]
  unfold SettlementAtomicity.settle
  rw [picked]
  change ∃ e, SettlementAtomicity.applySelected r live (.main d) = .rejected e
  cases applied : SettlementAtomicity.applyDiff r live d with
  | error e => exact ⟨e,by simp [SettlementAtomicity.applySelected,applied]⟩
  | ok pair =>
    obtain ⟨s,events⟩ := pair
    have facts := SettlementAtomicity.apply_ok_iff.mp applied
    exact False.elim (((SettlementAtomicity.preflight_spends facts.checked).2 _ selected).1 spent)

end LEE.V041.NativePublicationClaim
