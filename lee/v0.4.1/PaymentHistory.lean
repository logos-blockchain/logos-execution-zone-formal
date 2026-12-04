import PaymentHistoryPreparation

/-! Reachable histories of two *fixed* account updates. The numerical specification
admits either order and arbitrarily many retries. Its public balance, private live
note balances and spent predecessors are compared to the actual common-head ledger. -/
set_option autoImplicit false
namespace LEE.V041.PaymentHistory
open SpendBinding (Commitment)
open SettlementAtomicity (PublicAccount Fault)
open ReplaySettlement (publicSide)
open WorkStack (Side)
open LEE.Component (Open history Commutes)
abbrev Ledger := SettlementAtomicity.Ledger
abbrev Receipt := PreparedLedger.Receipt

inductive Book where
  | fresh | one (payer : Payer) | both (earlier : Payer)
  deriving DecidableEq, Repr

def Book.paid : Book → List Payer
  | .fresh => []
  | .one i => [i]
  | .both i => [i,other i]

def Book.available (b : Book) (i : Payer) : Bool := !b.paid.contains i

/-- The independent numerical step consumes a still-available predecessor once.
Its receipt classifies an identical replay using tagged commitment-freshness priority. -/
def decidePayment (b : Book) (i : Payer) : Receipt × Book :=
  if b.available i then
    (.main [], match b with | .fresh => .one i | .one prior => .both prior | .both prior => .both prior)
  else (.rejected .staleCommitment,b)

def ideal : Open Payer Receipt Empty Book := fun b i => Part.some (.ok (decidePayment b i))

def applyPayment (s : Ledger) (i : Payer) : Ledger :=
  let credit := { (s.accounts recipient).getD {} with data := (publicSide s).state recipient + amount i }
  let leaves := s.leaves ++ [note i]
  {s with accounts := fun a => if a = recipient then some credit else s.accounts a,
          leaves, registered := note i :: s.registered, roots := s.roots.insert (root leaves),
          spent := nullifier i :: s.spent}

def ledger (b : Book) := b.paid.foldl applyPayment genesis

def release : Open Payer Receipt Empty Ledger := fun s i => PreparedLedger.release context s (input i)

private def pubAfter (s : Ledger) (i : Payer) : Side :=
  ⟨fun a => if a = recipient then (publicSide s).state recipient + amount i else (publicSide s).state a,
   [(credit i,(publicSide s).state recipient)]⟩

/-- A stale retry's public call in isolation could still succeed; admission distinguishes
it using the frozen journal. Both initial public previews use the same ten-unit head. -/
theorem public_preview (b : Book) (i : Payer) :
    .ok (pubAfter (ledger b) i) ∈ Tagged.publicRun (ReplaySettlement.erase guest)
      (publicSide (ledger b)) (preparation i).word := by
  apply Tagged.public_iff_fuel.mpr
  cases b with
  | fresh => cases i <;> exact ⟨14,rfl⟩
  | one a | both a => cases a <;> cases i <;> exact ⟨14,rfl⟩

theorem openings_persist (b : Book) (i : Payer) : verifiedAt i (ledger b) := by
  cases b with
  | fresh => cases i <;> rfl
  | one a | both a => cases a <;> cases i <;> rfl

private theorem admitted_step {b i} (ok : admission (ledger b) (preparation i) (envelope i) = none) :
    .ok (PreparedLedger.record (ledger b) (ReplaySettlement.finish context.program guest root
      (ledger b) (ledger b) context.feeLimit (ReplaySettlement.transaction context.program guest
        (preparation i) (PreparedLedger.envelopeAt context (ledger b) (input i))) (.ok (pubAfter (ledger b) i)))) ∈
      release (ledger b) i := by
  exact Part.mem_map _ (ReplaySettlement.of_run (p := preparation i)
    (env := PreparedLedger.envelopeAt context (ledger b) (input i)) ok (public_preview b i))

private theorem rejected_step {b i} (bad : admission (ledger b) (preparation i) (envelope i) = some .staleCommitment) :
    .ok (.rejected .staleCommitment,ledger b) ∈ release (ledger b) i := by
  have skip : .rejected .staleCommitment ∈ ReplaySettlement.settle context.program guest root
      (ledger b) (ledger b) context.feeLimit (preparation i) (PreparedLedger.envelopeAt context (ledger b) (input i)) := by
    rw [ReplaySettlement.admission_first bad]
    exact Part.mem_some _
  exact Part.mem_map (fun out => Except.ok (ε := Empty) (PreparedLedger.record (ledger b) out)) skip

/-- Commutation with the real prepared-ledger release entry point on this reachable
slice. The two accepted steps check the full successor ledger, not only a balance. -/
theorem release_refines : Commutes ledger ideal release := by
  intro b i
  apply Part.eq_some_iff.mpr
  change .ok ((decidePayment b i).1,ledger (decidePayment b i).2) ∈ release (ledger b) i
  cases b with
  | fresh => cases i <;> exact admitted_step rfl
  | one a | both a =>
    cases a <;> cases i <;> first | exact rejected_step rfl | exact admitted_step rfl

/-- The two openings use distinct authenticated slots, distinct predecessor nullifiers
and a distinct symbolic tree root for every reachable log. -/
theorem distinct_resources :
    nullifier .first ≠ nullifier .second ∧ position .first ≠ position .second ∧
    ([Book.fresh,.one .first,.one .second,.both .first,.both .second].map
       (fun b => root (ledger b).leaves)).Nodup := by decide

/-- Read the latest regular version from the actual ordered leaf log. An already
spent version cannot supply available funds. The key is that account's opening. -/
def availableBalance (s : Ledger) (i : Payer) : Option Nat := do
  let c ← s.leaves.reverse.find? fun
    | .account who _ => who == owner i
    | _ => false
  let .account _ version := c | none
  if hash (.update c (key i)) ∈ s.spent then none else NativeCreditWire.readBalance version.data

def inventory (s : Ledger) : Option Nat := do
  let a ← availableBalance s .first
  let b ← availableBalance s .second
  return a + b + (publicSide s).state recipient

theorem balances (b : Book) :
    (∀ i, availableBalance (ledger b) i = some (if b.available i then funds i else funds i - amount i)) ∧
    (publicSide (ledger b)).state recipient = 10 + (b.paid.map amount).sum ∧
    (ledger b).spent = b.paid.reverse.map nullifier ∧ inventory (ledger b) = some 20 := by
  cases b with
  | fresh => exact ⟨fun i => by cases i <;> rfl,rfl,rfl,rfl⟩
  | one a | both a => cases a <;> exact ⟨fun i => by cases i <;> rfl,rfl,rfl,rfl⟩

theorem histories : Commutes ledger (history ideal) (history release) := release_refines.history

/-- Recover the smaller availability state from ledger data. The spent list is
newest-first, so two successful payments also determine their order. Only the five
reachable row lists are valid on the fixed, initially unspent two-note slice. -/
def readBook (s : Ledger) : Option Book :=
  match s.spent with
  | [] => some .fresh
  | [n] => if n = nullifier .first then some (.one .first) else
      if n = nullifier .second then some (.one .second) else none
  | [n,m] => if n = nullifier .second ∧ m = nullifier .first then some (.both .first) else
      if n = nullifier .first ∧ m = nullifier .second then some (.both .second) else none
  | _ => none

theorem read_ledger (b : Book) : readBook (ledger b) = some b := by
  cases b with
  | fresh => rfl
  | one i | both i => cases i <;> rfl

theorem ledger_injective : Function.Injective ledger := by
  intro a b eq
  exact Option.some.inj ((read_ledger a).symm.trans ((congrArg readBook eq).trans (read_ledger b)))

/-- On the represented image this equivalence reads the concrete chronology back
into the smaller ledger. It compares the complete receipt list at the same input list. -/
theorem history_iff {b t xs rs} :
    .ok (rs,ledger t) ∈ history release (ledger b) xs ↔ .ok (rs,t) ∈ history ideal b xs := by
  rw [histories b xs,Part.mem_map_iff]
  constructor
  · rintro ⟨out,ran,eq⟩
    cases out with
    | error e => exact nomatch e
    | ok pair =>
      obtain ⟨outputs,next⟩ := pair
      obtain ⟨rfl,states⟩ := Prod.mk.inj (Except.ok.inj eq)
      cases ledger_injective states
      exact ran
  · intro ran; exact ⟨_,ran,rfl⟩

/-- Any finite sequence of the two fixed payments, in either order with any retries,
preserves the full twenty units in *available* account versions and public funds.
Its reject/accept receipt sequence is produced by the independent availability book. -/
theorem history_inventory {xs os final} (ran : .ok (os,final) ∈ history release genesis xs) :
    ∃ b, .ok (os,b) ∈ history ideal .fresh xs ∧ final = ledger b ∧
      inventory final = some 20 ∧ final.spent = b.paid.reverse.map nullifier := by
  change _ ∈ history release (ledger .fresh) xs at ran
  rw [histories .fresh xs] at ran
  obtain ⟨out,seen,eq⟩ := (Part.mem_map_iff _).mp ran
  cases out with
  | error e => exact nomatch e
  | ok pair =>
    obtain ⟨receipts,b⟩ := pair
    cases eq
    exact ⟨b,seen,rfl,(balances b).2.2.2,(balances b).2.2.1⟩

private def paidReceipt (i : Payer) : Receipt → List Payer
  | .main _ => [i]
  | _ => []

def successful (xs : List Payer) (rs : List Receipt) :=
  (xs.zip rs).flatMap fun (i,r) => paidReceipt i r

private theorem next_paid (b : Book) (i : Payer) :
    (decidePayment b i).2.paid = b.paid ++ paidReceipt i (decidePayment b i).1 := by
  cases b with
  | fresh => cases i <;> rfl
  | one a | both a => cases a <;> cases i <;> rfl

private theorem account_history {b t xs rs} (ran : .ok (rs,t) ∈ history ideal b xs) :
    t.paid = b.paid ++ successful xs rs := by
  induction xs generalizing b rs with
  | nil =>
    change Except.ok (ε := Empty) (rs,t) ∈ Part.some (.ok ([],b)) at ran
    cases Part.mem_some_iff.mp ran
    simp [successful]
  | cons i xs ih =>
    obtain ⟨r,u,tail,one,rest,rfl⟩ := Component.history_cons.mp ran
    obtain eq := Except.ok.inj (Part.mem_some_iff.mp one)
    have paid := next_paid b i
    rw [← eq] at paid
    rw [ih rest,paid,List.append_assoc]
    rfl

/-- Exactly the fixed presentations with successful receipts contribute to the
spent set, newest first. No presentation can have two successful receipts, even
if arbitrary retries are interleaved before and after the other payment. -/
theorem no_duplicate_acceptance {xs rs final} (ran : .ok (rs,final) ∈ history release genesis xs) :
    (successful xs rs).Nodup ∧ final.spent = (successful xs rs).reverse.map nullifier := by
  obtain ⟨b,model,_,_,spent⟩ := history_inventory ran
  have eq : b.paid = successful xs rs := account_history model
  rw [← eq]
  refine ⟨?_,spent⟩
  cases b with
  | fresh => decide
  | one i | both i => cases i <;> decide

/-- A concrete serial execution, with the second inclusion using the actual
first applied ledger. Both inputs were already prepared over the two genesis leaves.
The old leaves stay in place as history, and the decoded available versions change. -/
theorem three_then_four :
    verifiedAt .first genesis ∧ verifiedAt .second genesis ∧
    .ok (.main [],ledger (.one .first)) ∈ release genesis .first ∧
    (publicSide (ledger (.one .first))).state recipient = 13 ∧
    .ok (.main [],ledger (.both .first)) ∈ release (ledger (.one .first)) .second ∧
    (publicSide (ledger (.both .first))).state recipient = 17 ∧
    availableBalance (ledger (.one .first)) .first = some 1 ∧
    availableBalance (ledger (.one .first)) .second = some 6 ∧
    availableBalance (ledger (.both .first)) .first = some 1 ∧
    availableBalance (ledger (.both .first)) .second = some 2 ∧
    (ledger (.both .first)).leaves = initialLeaves ++ [note .first,note .second] ∧
    (ledger (.both .first)).spent = [nullifier .second,nullifier .first] ∧
    .ok (.rejected .staleCommitment,ledger (.both .first)) ∈ release (ledger (.both .first)) .first := by
  exact ⟨(prepared_at_ten _).1,(prepared_at_ten _).1,admitted_step (b := .fresh) rfl,rfl,
    admitted_step (b := .one .first) rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rejected_step rfl⟩

end LEE.V041.PaymentHistory
