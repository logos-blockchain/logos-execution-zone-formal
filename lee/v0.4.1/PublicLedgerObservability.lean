import PaymentHistoryPreparation

/-! Two private updates of one counter open the same predecessor and produce
different successor notes. The first one changes no public guest cell. It
changes whether the other update can commit by spending their common nullifier. -/
set_option autoImplicit false
namespace LEE.V041.PublicLedgerObservability
open PaymentHistory (Payer)
open ReplaySettlement (Guest Preparation Envelope publicSide)
open PreparedLedger (Attempt Context release)
private abbrev Ledger := SettlementAtomicity.Ledger

private abbrev payer := Payer.first
private abbrev owner := PaymentHistory.owner payer
private abbrev genesis := PaymentHistory.genesis
private abbrev nullifier := PaymentHistory.nullifier payer
private abbrev root := PaymentHistory.root

private def counter : Guest := fun _ call before =>
  some ⟨⟨before + call.message,[]⟩,[],[]⟩

private def preparation (increment : Nat) : Preparation :=
  let start := PaymentHistory.initial payer
  ⟨owner,increment,start,[],[],
   ⟨fun a => if a = owner then start.state owner + increment else start.state a,
    [(⟨none,owner,increment⟩,start.state owner)]⟩⟩

private def successor (increment : Nat) : SpendBinding.Commitment :=
  .account owner (ReplaySettlement.AccountUpdate.successor PaymentHistory.advance
    (PaymentHistory.key payer) (preparation increment) (PaymentHistory.opening payer))

private def envelope (increment : Nat) : Envelope :=
  {notes := [successor increment], spends := [(nullifier, root genesis.leaves)]}

def context : Context :=
  ⟨counter,fun _ => 1,root,NativeCreditWire.limit,PaymentHistory.admission⟩

def input (increment : Nat) : Attempt context.guest :=
  ⟨preparation increment,Tagged.private_iff_fuel.mpr ⟨6,rfl⟩,envelope increment⟩

def afterOne : Ledger :=
  let leaves := genesis.leaves ++ [successor 1]
  { genesis with
    leaves := leaves
    registered := successor 1 :: genesis.registered
    spent := [nullifier]
    roots := genesis.roots.insert (root leaves) }

private def opensAt (s : Ledger) (increment : Nat) : Prop :=
  ReplaySettlement.AccountUpdate.envelope? PaymentHistory.hash PaymentHistory.rootId
    PaymentHistory.advance (PaymentHistory.key payer) (preparation increment)
    (PaymentHistory.opening payer) s.leaves [] [] none = some (envelope increment)

private theorem admitted (s : Ledger) (increment : Nat)
    (ok : context.admission s (preparation increment) (envelope increment) = none) :
    let a := input increment
    let env := PreparedLedger.envelopeAt context s a
    let result := ReplaySettlement.finish context.program counter root s s context.feeLimit
      (ReplaySettlement.transaction context.program counter a.preparation env) (.ok (publicSide s))
    .ok (PreparedLedger.record s result) ∈ release context s a := by
  exact Part.mem_map _ (ReplaySettlement.of_run (p := preparation increment)
    (env := PreparedLedger.envelopeAt context s (input increment)) ok
    (Tagged.public_iff_fuel.mpr ⟨5,rfl⟩))

private theorem denied :
    .ok (.rejected (.spentNullifier nullifier),afterOne) ∈ release context afterOne (input 2) := by
  have rejected : .rejected (.spentNullifier nullifier) ∈ ReplaySettlement.settle
      context.program counter root afterOne afterOne context.feeLimit (preparation 2)
      (PreparedLedger.envelopeAt context afterOne (input 2)) := by
    rw [ReplaySettlement.admission_first (e := .spentNullifier nullifier) (by rfl)]
    exact Part.mem_some _
  exact Part.mem_map _ rejected

/-- Both preparations open at the common initial head. The second opening
still verifies after the first commit, its own successor is fresh, and the
actual admission preflight now reports the spent predecessor. -/
theorem private_updates_change_admission :
    opensAt genesis 1 ∧ opensAt genesis 2 ∧ opensAt afterOne 2 ∧
    successor 2 ∉ afterOne.registered ∧
    (publicSide genesis).state = (publicSide afterOne).state ∧
    .ok (.main [],afterOne) ∈ release context genesis (input 1) ∧
    (∃ next, .ok (.main [],next) ∈ release context genesis (input 2)) ∧
    .ok (.rejected (.spentNullifier nullifier),afterOne) ∈ release context afterOne (input 2) :=
  ⟨rfl,rfl,rfl,by decide,rfl,admitted genesis 1 rfl,⟨_,admitted genesis 2 rfl⟩,denied⟩

/-- No deterministic partial component over just the public guest cells can
preserve these receipts on every head for the same unannotated attempt. -/
theorem no_public_cells_receipt_hom :
    ¬ ∃ ideal : Component.Open (Attempt context.guest) PreparedLedger.Receipt Empty (Nat → Nat),
      Component.Commutes (fun s => (publicSide s).state) (release context) ideal := by
  rintro ⟨ideal,hom⟩
  obtain ⟨_,_,_,_,same,_,⟨next,main⟩,rejected⟩ := private_updates_change_admission
  have first := Part.mem_map (Component.mapState (fun s => (publicSide s).state)) main
  have second := Part.mem_map (Component.mapState (fun s => (publicSide s).state)) rejected
  rw [← hom genesis (input 2)] at first
  change _ ∈ ideal (publicSide genesis).state (input 2) at first
  rw [same] at first
  rw [← hom afterOne (input 2)] at second
  cases Part.mem_unique first second

end LEE.V041.PublicLedgerObservability
