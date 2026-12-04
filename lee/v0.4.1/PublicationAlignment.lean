import NativeCreditWire
import PublicationIdentity
import PublicationInventory

/-! # Native occurrence positions on an applied release branch

The full sequence of symbolic commitments determines the native layout.
Opening a sealed commitment uses witness data. The spent relation records
the release nullifier for each native claim recorded by this inventory.
Classification alone supplies no authority to mint and no proof of a debit.
Balance correspondence, private predecessor authenticity, and coverage of
all selected native transfers are separate obligations.
-/
set_option autoImplicit false
namespace LEE.V041.PublicationAlignment
open SpendBinding (Body Commitment Preimage Hashing)
open SettlementAtomicity (Ledger Publication Diff Applied logSuffix)
open LEE.Settlement.Value (Credit Funds Holding Step)
open LEE.Settlement.PublicationInventory (State project rank defer redeem addGaps)

def classify (owner : Nat → Holding Nat) (leaf : Commitment) : Option (Credit Nat) := do
  let pub ← PublicationIdentity.opening leaf
  if pub.body.from_.2 = 0 ∧ pub.body.to.2 = 0 then
    let n ← NativeCreditWire.decodeCredit pub.body.payload
    return ⟨owner pub.body.from_.1,owner pub.body.to.1,n.val⟩
  else none

@[simp] theorem classify_native (owner : Nat → Holding Nat) (src dst : Nat)
    (amount : NativeCreditWire.Amount) (rho : Option Nat) :
    classify owner (SpendBinding.publication (NativeCreditWire.body src dst amount.val) rho) =
      some ⟨owner src,owner dst,amount.val⟩ := by
  cases rho <;> simp [classify, SpendBinding.publication, PublicationIdentity.opening, NativeCreditWire.body]

theorem classify_gap {owner : Nat → Holding Nat} {leaf : Commitment} (gap : PublicationIdentity.opening leaf = none) :
    classify owner leaf = none := by simp [classify,gap]

structure Aligned (owner : Nat → Holding Nat) (keys : Nat → Nat) (hash : Preimage → Nat)
    (ledger : SettlementAtomicity.Ledger) (s : State Nat) : Prop where
  layout : s.layout = ledger.leaves.map (classify owner)
  valid : s.Valid
  spent : ∀ pos ∈ s.spent, ∃ p : Publication, ledger.leaves[pos]? = some p.commitment ∧
    hash (.message (keys p.body.to.1) p.commitment pos) ∈ ledger.spent

theorem empty_aligned (owner : Nat → Holding Nat) (keys : Nat → Nat) (hash : Preimage → Nat)
    (funds : Funds Nat) : Aligned owner keys hash {} ⟨funds,[],∅⟩ := by
  exact ⟨rfl,by intro p h; simp at h,by intro p h; simp at h⟩

theorem native_at {owner keys hash ledger s p c} {pos : Nat} (prior : Aligned owner keys hash ledger s)
    (placed : ledger.leaves[pos]? = some (Publication.commitment p)) (native : classify owner p.commitment = some c) :
    s.layout[pos]? = some (some c) := by simp [prior.layout,placed,native]

private theorem old_spent {owner keys hash ledger s r d final events} (prior : Aligned owner keys hash ledger s)
    (applied : Applied r ledger d final events) {pos} (spent : pos ∈ s.spent) :
    ∃ p : Publication, final.leaves[pos]? = some p.commitment ∧
      hash (.message (keys p.body.to.1) p.commitment pos) ∈ final.spent := by
  obtain ⟨p,placed,recorded⟩ := prior.spent pos spent
  exact ⟨p,by rw [applied.leaves,List.getElem?_append_left (List.getElem?_eq_some_iff.mp placed).choose]; exact placed,
    by rw [applied.spent]; exact List.mem_append_right _ recorded⟩

/-- A one-publication, no-note receipt appends an allocated native occurrence
at the same physical index in both ledgers and retains every earlier claim. -/
theorem after_issue {owner keys hash ledger s r d final events p c} (prior : Aligned owner keys hash ledger s)
    (applied : Applied r ledger d final events) (notesNil : d.notes = []) (onePub : d.published = [p])
    (native : classify owner p.commitment = some c) (free : Funds Nat) :
    Aligned owner keys hash final (defer s free c) := by
  refine ⟨?_,LEE.Settlement.PublicationInventory.valid_defer free c prior.valid,fun _ => old_spent prior applied⟩
  simp [defer,prior.layout,applied.leaves,logSuffix,notesNil,onePub,native]

/-- An opened row fixes the nullifier even before the historical proof is
compared with this branch's actual leaf at the proposed position. -/
theorem opened_binding {D : Type} {h : Hashing D} {keys hash rootId leaves pos p path row}
    (opened : SettlementSpend.OpensRow h keys hash rootId leaves
      (.message p.body p.randomness pos path) row) :
    row.1 = hash (.message (keys p.body.to.1) (Publication.commitment p) pos) := by
  obtain ⟨_,_,_,rfl⟩ := opened
  rfl

/-- Preflight rejects previously committed nullifiers. Alignment and the
matched physical leaf convert this to freshness of this native position. -/
theorem claim_fresh {owner keys hash ledger s r d final events pos p row} (prior : Aligned owner keys hash ledger s)
    (applied : Applied r ledger d final events) (placed : ledger.leaves[pos]? = some (Publication.commitment p))
    (selected : row ∈ d.spends)
    (binding : row.1 = hash (.message (keys p.body.to.1) p.commitment pos)) : pos ∉ s.spent := by
  intro used
  obtain ⟨old,leaf,recorded⟩ := prior.spent pos used
  have eq := congrArg PublicationIdentity.opening (Option.some.inj (leaf.symm.trans placed))
  simp only [PublicationIdentity.opening_commitment, Option.some.injEq] at eq
  subst old
  exact (SettlementAtomicity.preflight_spends applied.checked).2 row selected |>.1 (binding.symm ▸ recorded)

/-- The newly consumed position records the selected message nullifier.
All new leaves in this specialization are gaps, such as an account
successor and a filler note emitted by a private claim. -/
theorem after_claim {grant : Holding Nat → Prop} {owner keys hash ledger s r d final events pos p c row n}
    (prior : Aligned owner keys hash ledger s) (applied : Applied r ledger d final events)
    (placed : ledger.leaves[pos]? = some (Publication.commitment p)) (native : classify owner p.commitment = some c)
    (selected : row ∈ d.spends) (binding : row.1 = hash (.message (keys p.body.to.1) p.commitment pos))
    (gaps : (logSuffix d).map (classify owner) = List.replicate n none) :
    Aligned owner keys hash final (addGaps (redeem s pos c) n) ∧
    Step grant (LEE.Settlement.PublicationInventory.project s) (.claim (rank s.layout pos))
      (LEE.Settlement.PublicationInventory.project (addGaps (redeem s pos c) n)) := by
  have hit := native_at prior placed native
  have fresh := claim_fresh prior applied placed selected binding
  refine ⟨⟨?_,LEE.Settlement.PublicationInventory.valid_addGaps _ n
    (LEE.Settlement.PublicationInventory.valid_redeem prior.valid hit),?_⟩,?_⟩
  · simp [addGaps,redeem,prior.layout,applied.leaves,gaps]
  · intro i seen
    rcases Finset.mem_insert.mp seen with rfl | old
    · refine ⟨p,?_,?_⟩
      · rw [applied.leaves,List.getElem?_append_left (List.getElem?_eq_some_iff.mp placed).choose]
        exact placed
      · rw [applied.spent,← binding]
        exact List.mem_append_left _ (List.mem_map_of_mem selected)
    · exact old_spent prior applied old
  · rw [LEE.Settlement.PublicationInventory.project_addGaps]
    exact LEE.Settlement.PublicationInventory.settle_claim hit fresh

end LEE.V041.PublicationAlignment
