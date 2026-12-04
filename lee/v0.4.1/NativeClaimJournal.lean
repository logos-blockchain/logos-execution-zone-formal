import NativeCreditWire
import PublicationIdentity

/-! # Two private actions for a quiet native message claim at LEE v0.4.1

The recipient is a canonical private native account with only a native actor
cell. Its predecessor is the empty account at initialization or the witnessed
account at a checked Merkle position. The witness supplies the successor nonce
from its transition; derivation, proof verification and ciphertext are outside
this projection. The private circuit consumes the authenticated message body
as the root, emits one real recipient successor and one dummy for the claimed
message, and sorts nullifier rows independently of successor commitments.
See privacy_preserving_circuit/src/main.rs:68–91, output.rs:51–66,120–151,
155–193,252–298 and state_machine/core/src/native_token.rs:62–79 at 34782113.
The two order bits cover both possible comparisons in each tagged sort. -/
set_option autoImplicit false
namespace LEE.V041.NativeClaimJournal
open SpendBinding (Hashing Action AccountSpend Preimage Commitment Body KnownRoot Admitted)
open SettlementAtomicity (Journal Tx)
open NativeCreditWire (Amount receive readBalance balanceCell limit)

structure Witness (D : Type) where
  receiver : AccountSpend D
  nextNonce : Nat
  body : Body
  randomness : Option Nat
  position : Nat
  path : List D
  fillerSeed : Nat

variable {D : Type}

def Witness.account (w : Witness D) : Action D := .account w.receiver
def Witness.message (w : Witness D) : Action D := .message w.body w.randomness w.position w.path
def Witness.successor (w : Witness D) (balance : Nat) : Commitment :=
  .account w.receiver.owner ⟨w.nextNonce,balanceCell balance⟩

def pair {α : Type} (reverse : Bool) (first second : α) : List α :=
  if reverse then [second,first] else [first,second]

def Witness.actions (w : Witness D) (reverseRows : Bool) := pair reverseRows w.account w.message

def journal (keys : Nat → Nat) (hash : Preimage → Nat) (rootId : D → Nat)
    (dummyId : Nat → Nat → Nat) (w : Witness D) (reverseRows reverseNotes : Bool)
    (accountRoot messageRoot : D) (balance : Nat) : Journal :=
  let messageNf := hash (w.message.preimage keys)
  {spends := pair reverseRows (hash (w.account.preimage keys),rootId accountRoot) (messageNf,rootId messageRoot),
   notes := pair reverseNotes (w.successor balance) (.dummy (dummyId messageNf w.fillerSeed))}

def prepare (h : Hashing D) (keys : Nat → Nat) (hash : Preimage → Nat) (rootId : D → Nat)
    (dummyId : Nat → Nat → Nat) (w : Witness D) (reverseRows reverseNotes : Bool) : Option Journal := do
  let ar ← SettlementSpend.anchor h w.account
  let mr ← SettlementSpend.anchor h w.message
  let before ← readBalance w.receiver.predecessor.data
  let after ← receive w.receiver.owner w.body before
  return journal keys hash rootId dummyId w reverseRows reverseNotes ar mr after

def transaction (j : Journal) : Tx := {journal := j}

theorem prepare_iff {h : Hashing D} {keys hash rootId dummyId w rr rc j} :
    prepare h keys hash rootId dummyId w rr rc = some j ↔
      ∃ ar mr before after, SettlementSpend.anchor h w.account = some ar ∧
        SettlementSpend.anchor h w.message = some mr ∧ readBalance w.receiver.predecessor.data = some before ∧
        receive w.receiver.owner w.body before = some after ∧
        j = journal keys hash rootId dummyId w rr rc ar mr after := by
  simp [prepare,Option.bind_eq_some_iff,eq_comm (a := j)]

/-- Even when the predecessor has a well-formed native balance, acceptance
requires a successful native credit, including checked addition, and both
canonical membership positions must fit their supplied paths. -/
theorem prepare_body_iff {h : Hashing D} {keys hash rootId dummyId w rr rc j src before}
    (amount : Amount) (credit : w.body = NativeCreditWire.body src w.receiver.owner amount.val)
    (pre : readBalance w.receiver.predecessor.data = some before) :
    prepare h keys hash rootId dummyId w rr rc = some j ↔
      before + amount.val ≤ limit ∧ ∃ ar mr,
        SettlementSpend.anchor h w.account = some ar ∧ SettlementSpend.anchor h w.message = some mr ∧
        j = journal keys hash rootId dummyId w rr rc ar mr (before+amount.val) := by
  rw [prepare_iff]
  constructor
  · rintro ⟨ar,mr,b,n,ha,hm,hb,hn,rfl⟩
    cases pre.symm.trans hb
    rw [credit,NativeCreditWire.receive_body] at hn
    split at hn <;> simp_all
  · rintro ⟨fits,ar,mr,ha,hm,rfl⟩
    exact ⟨ar,mr,before,_,ha,hm,pre,by simp [credit,NativeCreditWire.receive_body,fits],rfl⟩

private theorem admitted_root {h : Hashing D} {leaves r} (a : Action D)
    (accepted : Admitted h leaves a) (anchor : SettlementSpend.anchor h a = some r) :
    KnownRoot h leaves r := by
  cases a with
  | account input =>
    cases input with
    | init => cases anchor; exact accepted
    | update => obtain ⟨actual,checked,known⟩ := accepted; cases checked.symm.trans anchor; exact known
  | dummy => cases anchor; exact accepted
  | message => obtain ⟨actual,checked,known⟩ := accepted; cases checked.symm.trans anchor; exact known

/-- Each ordered nullifier/root row opens to its actual action. The journal's
commitment order is free to differ from its spend-row order. -/
theorem prepared_opens {h : Hashing D} {keys hash rootId dummyId w rr rc j leaves}
    (prepared : prepare h keys hash rootId dummyId w rr rc = some j)
    (account : Admitted h leaves w.account) (message : Admitted h leaves w.message) :
    SettlementSpend.Opens h keys hash rootId leaves (w.actions rr) j.spends := by
  obtain ⟨ar,mr,_,n,ha,hm,_,_,rfl⟩ := prepare_iff.mp prepared
  have a : SettlementSpend.OpensRow h keys hash rootId leaves w.account
      (hash (w.account.preimage keys),rootId ar) := ⟨ar,ha,admitted_root _ account ha,rfl⟩
  have m : SettlementSpend.OpensRow h keys hash rootId leaves w.message
      (hash (w.message.preimage keys),rootId mr) := ⟨mr,hm,admitted_root _ message hm,rfl⟩
  cases rr
  · exact .cons a (.cons m .nil)
  · exact .cons m (.cons a .nil)

private theorem has_anchor {h : Hashing D} {leaves} (a : Action D) (ok : Admitted h leaves a) :
    ∃ r, SettlementSpend.anchor h a = some r := by
  cases a with
  | account input =>
    cases input with
    | init => exact ⟨_,rfl⟩
    | update => obtain ⟨r,checked,_⟩ := ok; exact ⟨r,checked⟩
  | dummy => exact ⟨_,rfl⟩
  | message => obtain ⟨r,checked,_⟩ := ok; exact ⟨r,checked⟩

/-- Admissible receiver and message openings, valid balance encoding and
available capacity suffice to produce all four order combinations. -/
theorem prepare_all_orders {h : Hashing D} (keys : Nat → Nat) (hash : Preimage → Nat)
    (rootId : D → Nat) (dummyId : Nat → Nat → Nat) {w : Witness D} {leaves src before}
    (amount : Amount) (credit : w.body = NativeCreditWire.body src w.receiver.owner amount.val)
    (pre : readBalance w.receiver.predecessor.data = some before) (fits : before + amount.val ≤ limit)
    (account : Admitted h leaves w.account) (message : Admitted h leaves w.message) (rr rc : Bool) :
    ∃ j, prepare h keys hash rootId dummyId w rr rc = some j ∧
      SettlementSpend.Opens h keys hash rootId leaves (w.actions rr) j.spends := by
  obtain ⟨ar,ha⟩ := has_anchor _ account
  obtain ⟨mr,hm⟩ := has_anchor _ message
  have built := (prepare_body_iff (keys := keys) (hash := hash) (rootId := rootId)
    (dummyId := dummyId) (rr := rr) (rc := rc) amount credit pre).mpr ⟨fits,ar,mr,ha,hm,rfl⟩
  exact ⟨_,built,prepared_opens built account message⟩

theorem selected_prepared {h : Hashing D} {keys hash rootId dummyId w rr rc j}
    (prepared : prepare h keys hash rootId dummyId w rr rc = some j) (validation : SettlementAtomicity.Ledger)
    (replay : SettlementAtomicity.Replay) :
    SettlementAtomicity.select validation replay (transaction j) =
      .main {notes := j.notes, spends := j.spends} := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := prepare_iff.mp prepared
  cases rc <;> rfl

/-- The actual applied main journal adds the claimed position's nullifier and
the receiver's funded successor. Both were derived by the private native
handler. The recipient note is not obtained by pairing it with a spend row. -/
theorem applied_main_claim {h : Hashing D} {keys hash rootId dummyId w rr rc j src before}
    (amount : Amount) (credit : w.body = NativeCreditWire.body src w.receiver.owner amount.val)
    (pre : readBalance w.receiver.predecessor.data = some before)
    (prepared : prepare h keys hash rootId dummyId w rr rc = some j)
    {rootOf validation live replay final events}
    (applied : SettlementAtomicity.settle rootOf validation live replay (transaction j) = .main (final,events)) :
    before + amount.val ≤ limit ∧
    readBalance (balanceCell (before+amount.val)) = some (before+amount.val) ∧
    w.successor (before+amount.val) ∈ final.leaves ∧
    hash (w.message.preimage keys) ∈ final.spent ∧ hash (w.message.preimage keys) ∉ live.spent ∧
    final.leaves = live.leaves ++ j.notes ∧ final.spent = j.spends.map Prod.fst ++ live.spent ∧ events = [] := by
  obtain ⟨fits,ar,mr,_,_,jEq⟩ := (prepare_body_iff amount credit pre).mp prepared
  have picked := selected_prepared prepared validation replay
  unfold SettlementAtomicity.settle at applied
  rw [picked] at applied
  have graph := SettlementAtomicity.application_iff.mp applied
  cases graph with
  | main effect =>
    have logs := effect.leaves
    simp only [SettlementAtomicity.logSuffix,List.map_nil,List.append_nil] at logs
    have spent := effect.spent
    have fresh := (SettlementAtomicity.preflight_spends effect.checked).2
    refine ⟨fits,NativeCreditWire.read_balance fits,?_,?_,?_,logs,spent,effect.events⟩
    · rw [logs,jEq]
      cases rc <;> simp [journal,pair]
    · rw [spent,jEq]
      cases rr <;> simp [journal,pair]
    · apply (fresh (hash (w.message.preimage keys),rootId mr) ?_).1
      change _ ∈ j.spends
      rw [jEq]
      cases rr <;> simp [journal,pair]

end LEE.V041.NativeClaimJournal
