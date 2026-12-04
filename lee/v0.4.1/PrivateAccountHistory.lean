import PublicationAlignment
import PrivateAccountHistoryValue

/-! A current version for one native account in an append-only history. An old note
can still have a valid historical membership proof. Once superseded, its account
nullifier excludes it from a fresh accepted row. The implicit empty initialization
is covered by the same nullifier convention as an update of the empty note. -/
set_option autoImplicit false
namespace LEE.V041.PrivateAccountHistory
open SpendBinding (Account AccountSpend Commitment Preimage Digest)
open SettlementAtomicity (Ledger Diff Applied logSuffix Fault Publication)
open LEE.Settlement (Outcome)
open LEE.Settlement.PublicationInventory (State project)
open LEE.Settlement.Value (Holding Funds Op Run)
open NativeCreditWire (readBalance balanceCell limit)

def nf (keys : Nat → Nat) (hash : Preimage → Nat) (who : Nat) (v : Account) : Nat :=
  hash (.update (.account who v) (keys who))

def Historical (l : SettlementAtomicity.Ledger) (who : Nat) (v : Account) : Prop :=
  v = {} ∨ .account who v ∈ l.leaves

structure Represented (keys : Nat → Nat) (hash : Preimage → Nat) (who : Nat)
    (l : SettlementAtomicity.Ledger) (s : State Nat) (v : Account) : Prop where
  current : Historical l who v
  available : nf keys hash who v ∉ l.spent
  balance : readBalance v.data = some (s.funds (.hidden who))
  superseded : ∀ u, Historical l who u → u ≠ v → nf keys hash who u ∈ l.spent

theorem Represented.unique {keys hash who l s t u v}
    (a : Represented keys hash who l s u) (b : Represented keys hash who l t v) : u = v := by
  by_contra different
  exact a.available (b.superseded _ a.current different)

/-- A checkpoint that omitted the earlier spend of the implicit initialization
can expose two live alternatives. Such a checkpoint cannot represent one account. -/
theorem no_two_fresh_versions {keys hash who l s v u w}
    (rep : Represented keys hash who l s v)
    (uOld : Historical l who u) (uFresh : nf keys hash who u ∉ l.spent)
    (wOld : Historical l who w) (wFresh : nf keys hash who w ∉ l.spent) : u = w := by
  have current (a : Account) (old : Historical l who a) (fresh : nf keys hash who a ∉ l.spent) : a = v := by
    by_contra other
    exact fresh (rep.superseded a old other)
  exact (current u uOld uFresh).trans (current w wOld wFresh).symm

theorem genesis (keys : Nat → Nat) (hash : Preimage → Nat) (who : Nat) (funds : Funds Nat)
    (zero : funds (.hidden who) = 0) :
    Represented keys hash who {} ⟨funds,[],∅⟩ {} := by
  refine ⟨Or.inl rfl,by simp,?_,?_⟩
  · simp [zero,readBalance]
  · intro u eligible different
    rcases eligible with rfl | occurs
    · contradiction
    · simp at occurs

theorem admitted_historical {l : SettlementAtomicity.Ledger} (w : AccountSpend Digest)
    (accepted : SpendBinding.Admitted SpendBinding.symbolic l.leaves (.account w)) :
    Historical l w.owner w.predecessor := by
  cases w with
  | init => exact Or.inl rfl
  | update who u p path =>
    obtain ⟨i,atPos⟩ := List.getElem?_eq_some_iff.mp (SpendBinding.symbolic_member_leaf accepted)
    exact Or.inr (atPos ▸ List.getElem_mem i)

theorem Represented.predecessor_of_admitted {keys hash who l s v} (rep : Represented keys hash who l s v)
    {w : AccountSpend Digest} (owner : w.owner = who)
    (accepted : SpendBinding.Admitted SpendBinding.symbolic l.leaves (.account w))
    (fresh : hash ((SpendBinding.Action.account w).preimage keys) ∉ l.spent) :
    w.predecessor = v := by
  subst who
  by_contra old
  exact fresh (rep.superseded _ (admitted_historical w accepted) old)

theorem Represented.balance_of_admitted {keys hash who l s v} (rep : Represented keys hash who l s v)
    {w : AccountSpend Digest} (owner : w.owner = who)
    (accepted : SpendBinding.Admitted SpendBinding.symbolic l.leaves (.account w))
    (fresh : hash ((SpendBinding.Action.account w).preimage keys) ∉ l.spent) :
    readBalance w.predecessor.data = some (s.funds (.hidden who)) := by
  rw [rep.predecessor_of_admitted owner accepted fresh,rep.balance]

/-- Freshness is local to the next account nullifier. A fresh nonce could still
collide under the chosen hash with an old spend or a simultaneously selected row. -/
def FreshOutput (keys : Nat → Nat) (hash : Preimage → Nat) (who : Nat) (l : SettlementAtomicity.Ledger) (d : Diff)
    (v : Account) : Prop :=
  nf keys hash who v ∉ l.spent ∧ nf keys hash who v ∉ d.spends.map Prod.fst

def nativeVersion (nonce balance : Nat) : Account := ⟨nonce,balanceCell balance⟩

/-- The two footprints concern just the tracked account. Other owners may publish
notes, spend nullifiers and transfer native value in the same transaction. -/
inductive AccountEffect (keys : Nat → Nat) (hash : Preimage → Nat) (who : Nat) (l : SettlementAtomicity.Ledger) (d : Diff)
    (s t : State Nat) (v : Account) : Account → Prop where
  | unrelated (noNote : ∀ u, .account who u ∉ logSuffix d)
      (spared : nf keys hash who v ∉ d.spends.map Prod.fst)
      (framed : t.funds (.hidden who) = s.funds (.hidden who)) :
      AccountEffect keys hash who l d s t v v
  | advance (nonce : Nat) (fits : t.funds (.hidden who) ≤ limit)
      (spent : nf keys hash who v ∈ d.spends.map Prod.fst)
      (published : .account who (nativeVersion nonce (t.funds (.hidden who))) ∈ logSuffix d)
      (only : ∀ u, .account who u ∈ logSuffix d → u = nativeVersion nonce (t.funds (.hidden who)))
      (fresh : FreshOutput keys hash who l d (nativeVersion nonce (t.funds (.hidden who)))) :
      AccountEffect keys hash who l d s t v (nativeVersion nonce (t.funds (.hidden who)))

theorem AccountEffect.preserve {keys hash who l d s t v v' root final events}
    (effect : AccountEffect keys hash who l d s t v v') (rep : Represented keys hash who l s v)
    (applied : Applied root l d final events) : Represented keys hash who final t v' := by
  have split (u : Account) (h : Historical final who u) :
      Historical l who u ∨ .account who u ∈ logSuffix d := by
    rcases h with rfl | mem
    · exact .inl (.inl rfl)
    · rw [applied.leaves,List.mem_append] at mem
      exact mem.imp Or.inr id
  have kept (u : Account) (earlier : Historical l who u) : Historical final who u := by
    rcases earlier with rfl | mem
    · exact .inl rfl
    · exact .inr (applied.leaves ▸ List.mem_append_left _ mem)
  cases effect with
  | unrelated noNote spared framed =>
    refine ⟨kept _ rep.current,?_,framed ▸ rep.balance,?_⟩
    · simp [applied.spent,spared,rep.available]
    · intro u h ne
      rcases split u h with old | new
      · exact applied.spent ▸ List.mem_append_right _ (rep.superseded _ old ne)
      · exact (noNote u new).elim
  | advance nonce fits spent published only fresh =>
    refine ⟨.inr (applied.leaves ▸ List.mem_append_right _ published),?_,
      NativeCreditWire.read_balance fits,?_⟩
    · simp [applied.spent,fresh.1,fresh.2]
    · intro u h ne
      rcases split u h with old | new
      · by_cases previous : u = v
        · subst u; exact applied.spent ▸ List.mem_append_left _ spent
        · exact applied.spent ▸ List.mem_append_right _ (rep.superseded _ old previous)
      · exact (ne (only u new)).elim

/-- Changed physical positions are supplied as local row witnesses, and an arbitrary
historical prefix is retained. No post-ledger alignment is a premise. -/
structure LayoutDelta (owner : Nat → Holding Nat) (keys : Nat → Nat) (hash : Preimage → Nat)
    (l : SettlementAtomicity.Ledger) (d : Diff) (s t : State Nat) : Prop where
  append : t.layout = s.layout ++ (logSuffix d).map (PublicationAlignment.classify owner)
  kept : s.spent ⊆ t.spent
  consumed : ∀ pos ∈ t.spent, pos ∈ s.spent ∨ ∃ (p : Publication) (c : LEE.Settlement.Value.Credit Nat)
      (row : SettlementAtomicity.Spend), l.leaves[pos]? = some p.commitment ∧
      PublicationAlignment.classify owner p.commitment = some c ∧ row ∈ d.spends ∧
      row.1 = hash (.message (keys p.body.to.1) p.commitment pos)

theorem LayoutDelta.align {owner keys hash l d s t root final events} (delta : LayoutDelta owner keys hash l d s t)
    (old : PublicationAlignment.Aligned owner keys hash l s) (applied : Applied root l d final events) :
    PublicationAlignment.Aligned owner keys hash final t := by
  have slot {p : Nat} {c : LEE.Settlement.Value.Credit Nat} (hit : s.layout[p]? = some (some c)) :
      t.layout[p]? = some (some c) := by
    rw [delta.append,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
    exact hit
  have leaf {p : Nat} {c : Commitment} (hit : l.leaves[p]? = some c) : final.leaves[p]? = some c := by
    rw [applied.leaves,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
    exact hit
  constructor
  · rw [delta.append,old.layout,applied.leaves,List.map_append]
  · intro p used
    rcases delta.consumed p used with prior | ⟨pub,c,_,hit,native,_,_⟩
    · exact (old.valid p prior).imp fun _ => slot
    · exact ⟨c,slot (PublicationAlignment.native_at old hit native)⟩
  · intro p used
    rcases delta.consumed p used with prior | ⟨pub,_,row,hit,_,selected,binding⟩
    · obtain ⟨pub,hit,spent⟩ := old.spent p prior
      exact ⟨pub,leaf hit,applied.spent ▸ List.mem_append_right _ spent⟩
    · exact ⟨pub,leaf hit,applied.spent ▸ List.mem_append_left _
        (binding ▸ List.mem_map_of_mem (f := Prod.fst) selected)⟩

structure Snapshot where
  ledger : SettlementAtomicity.Ledger
  inventory : State Nat
  version : Account

structure Invariant (owner : Nat → Holding Nat) (keys : Nat → Nat) (hash : Preimage → Nat)
    (who : Nat) (at_ : Snapshot) : Prop where
  account : Represented keys hash who at_.ledger at_.inventory at_.version
  layout : PublicationAlignment.Aligned owner keys hash at_.ledger at_.inventory

def initial (funds : Funds Nat) : Snapshot := ⟨{},⟨funds,[],∅⟩,{}⟩

theorem initial_invariant (owner : Nat → Holding Nat) (keys : Nat → Nat) (hash : Preimage → Nat)
    (who : Nat) (funds : Funds Nat) (zero : funds (.hidden who) = 0) :
    Invariant owner keys hash who (initial funds) :=
  ⟨genesis keys hash who funds zero,PublicationAlignment.empty_aligned owner keys hash funds⟩

structure Movement (owner : Nat → Holding Nat) (keys : Nat → Nat) (hash : Preimage → Nat)
    (who : Nat) (grant : Holding Nat → Prop) (root : List Commitment → Nat)
    (before after : Snapshot) (d : Diff) (events : List Nat) (ops : List (Op Nat)) : Prop where
  applied : Applied root before.ledger d after.ledger events
  account : AccountEffect keys hash who before.ledger d before.inventory after.inventory before.version after.version
  positions : LayoutDelta owner keys hash before.ledger d before.inventory after.inventory
  value : Run grant (LEE.Settlement.PublicationInventory.project before.inventory) ops (LEE.Settlement.PublicationInventory.project after.inventory)

theorem Movement.preserve {owner keys hash who grant root before after d events ops}
    (move : Movement owner keys hash who grant root before after d events ops)
    (prior : Invariant owner keys hash who before) : Invariant owner keys hash who after :=
  ⟨move.account.preserve prior.account move.applied,move.positions.align prior.layout move.applied⟩

/-- Each accepted movement uses the selected tagged diff. In particular the reverted
movement starts from `before`, the same application head used by main or rejection.
The validation head and replay policy can change at each step. -/
inductive History (owner : Nat → Holding Nat) (keys : Nat → Nat) (hash : Preimage → Nat)
    (who : Nat) (grant : Holding Nat → Prop) (root : List Commitment → Nat) (origin : Snapshot) :
    List (Outcome Fault (List (Op Nat))) → Snapshot → Prop where
  | start : History owner keys hash who grant root origin [] origin
  | main {prev before after validation replay tx d events ops} :
      History owner keys hash who grant root origin prev before →
      SettlementAtomicity.select validation replay tx = .main d →
      Movement owner keys hash who grant root before after d events ops →
      History owner keys hash who grant root origin (prev ++ [.main ops]) after
  | fallback {prev before after validation replay tx cause d events ops} :
      History owner keys hash who grant root origin prev before →
      SettlementAtomicity.select validation replay tx = .reverted cause d →
      Movement owner keys hash who grant root before after d events ops →
      History owner keys hash who grant root origin (prev ++ [.reverted cause ops]) after
  | reject {prev before validation replay tx cause} :
      History owner keys hash who grant root origin prev before →
      SettlementAtomicity.settle root validation before.ledger replay tx = .rejected cause →
      History owner keys hash who grant root origin (prev ++ [.rejected cause]) before

theorem History.invariant {owner keys hash who grant root origin receipts final}
    (history : History owner keys hash who grant root origin receipts final)
    (base : Invariant owner keys hash who origin) : Invariant owner keys hash who final := by
  induction history with
  | start => exact base
  | main _ _ movement ih | fallback _ _ movement ih => exact movement.preserve ih
  | reject _ _ ih => exact ih

def operations : Outcome Fault (List (Op Nat)) → List (Op Nat)
  | .main ops | .reverted _ ops => ops
  | .rejected _ => []

private theorem append_run {grant a xs b ys c} (left : Run grant a xs b) (right : Run grant b ys c) :
    @Run Nat grant a (xs ++ ys) c := by
  induction left with
  | nil => exact right
  | cons move _ ih => exact .cons move (ih right)

theorem History.value_run {owner keys hash who grant root origin receipts final}
    (history : History owner keys hash who grant root origin receipts final) :
    Run grant (LEE.Settlement.PublicationInventory.project origin.inventory) (receipts.flatMap operations) (LEE.Settlement.PublicationInventory.project final.inventory) := by
  induction history with
  | start => exact .nil
  | main _ _ movement ih | fallback _ _ movement ih =>
    simpa [operations] using append_run ih movement.value
  | reject _ _ ih => simpa [operations] using ih

/-- Any future historical lookup, after any number of mixed or unrelated receipts.
Only witness admission and the selected row's live preflight are needed at read time. -/
theorem History.balance_of_selected {owner keys hash who grant root origin receipts final}
    (history : History owner keys hash who grant root origin receipts final)
    (base : Invariant owner keys hash who origin) {d : Diff} {w : AccountSpend Digest} {row}
    (tracked : w.owner = who)
    (accepted : SpendBinding.Admitted SpendBinding.symbolic final.ledger.leaves (.account w))
    (checked : SettlementAtomicity.preflight final.ledger d = none) (selected : row ∈ d.spends)
    (bound : row.1 = hash ((SpendBinding.Action.account w).preimage keys)) :
    readBalance w.predecessor.data = some (final.inventory.funds (.hidden who)) := by
  exact (history.invariant base).account.balance_of_admitted tracked accepted
    (bound ▸ ((SettlementAtomicity.preflight_spends checked).2 row selected).1)

theorem History.from_initial {owner keys hash who grant root funds receipts final}
    (history : History owner keys hash who grant root (initial funds) receipts final)
    (zero : funds (.hidden who) = 0) : Invariant owner keys hash who final :=
  history.invariant (initial_invariant owner keys hash who funds zero)

theorem History.historical_leaf {owner keys hash who grant root origin receipts final}
    (history : History owner keys hash who grant root origin receipts final)
    {pos : Nat} {c : Commitment} (found : origin.ledger.leaves[pos]? = some c) :
    final.ledger.leaves[pos]? = some c := by
  induction history with
  | start => exact found
  | main _ _ move ih | fallback _ _ move ih =>
    rw [move.applied.leaves,List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).choose]
    exact ih
  | reject _ _ ih => exact ih

theorem History.keeps_consumed {owner keys hash who grant root origin receipts final}
    (history : History owner keys hash who grant root origin receipts final) :
    origin.inventory.spent ⊆ final.inventory.spent := by
  induction history with
  | start => exact fun _ h => h
  | main _ _ move ih | fallback _ _ move ih => exact fun _ h => move.positions.kept (ih h)
  | reject _ _ ih => exact ih

/-- A historic native publication remains eligible at its original position as long
as its bound message nullifier is absent from the latest head. This permits
other claims, including claims of a different occurrence with identical body. -/
theorem History.available_at {owner keys hash who grant root origin receipts final}
    (history : History owner keys hash who grant root origin receipts final)
    (base : Invariant owner keys hash who origin) {pub : Publication} {pos : Nat} {c}
    (found : origin.ledger.leaves[pos]? = some pub.commitment)
    (native : PublicationAlignment.classify owner pub.commitment = some c)
    (unspent : hash (.message (keys pub.body.to.1) pub.commitment pos) ∉ final.ledger.spent) :
    final.inventory.layout[pos]? = some (some c) ∧ pos ∉ final.inventory.spent := by
  have prior := (history.invariant base).layout
  have same := history.historical_leaf found
  refine ⟨PublicationAlignment.native_at prior same native,?_⟩
  intro used
  obtain ⟨recorded,located,spent⟩ := prior.spent pos used
  have eq := congrArg PublicationIdentity.opening (Option.some.inj (located.symm.trans same))
  simp only [PublicationIdentity.opening_commitment,Option.some.injEq] at eq
  exact unspent (eq ▸ spent)

end LEE.V041.PrivateAccountHistory
