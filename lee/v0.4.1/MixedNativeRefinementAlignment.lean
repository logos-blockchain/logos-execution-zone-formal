import NativeLedgerBalance
import MixedNative
import PrivateAccountHistory

/-! Physical publication positions and the fee-inbox projection in a mixed native settlement. -/
set_option autoImplicit false
namespace LEE.V041.MixedNativeRefinement
open SpendBinding (Digest Preimage Commitment Admitted symbolic)
open SettlementAtomicity (Ledger Diff Applied Publication logSuffix)
open Settlement.Value (Holding)
open Settlement.PublicationInventory (State)
open Settlement.PrivateValue (Input)
open PublicationAlignment (Aligned classify)
open MixedNative (Witness Claim Terms Prepared)

def terms (payer : Nat) (t : Terms) : Settlement.PrivateValue.Terms :=
  ⟨payer,t.recipient,t.send.val,t.reserve.val⟩

def input (owner : Nat → Holding Nat) (src pos : Nat) (amount : NativeCreditWire.Amount) : Input :=
  ⟨pos,owner src,amount.val⟩

/-- An address assigned to fee custody is counted there exactly once. -/
def PublicBalances (inbox : Nat) (ledger : SettlementAtomicity.Ledger) (s : State Nat) : Prop :=
  (∀ addr, s.funds (if addr = inbox then .feeInbox else .public addr) =
    SettlementNativeFee.publicBalance ledger addr) ∧ s.funds (.public inbox) = 0

structure Located (owner : Nat → Holding Nat) (keys : Nat → Nat) (hash : Preimage → Nat)
    (live : SettlementAtomicity.Ledger) (payer : Nat) (i : Input) (row : SettlementAtomicity.Spend) where
  pub : Publication
  placed : live.leaves[i.position]? = some pub.commitment
  native : classify owner pub.commitment = some ⟨i.source,.hidden payer,i.amount⟩
  binding : row.1 = hash (.message (keys pub.body.to.1) pub.commitment i.position)

theorem row_nullifier {D} {h : SpendBinding.Hashing D} {keys hash rootId action row}
    (ok : MixedNative.row h keys hash rootId action = some row) : row.1 = hash (action.preimage keys) := by
  obtain ⟨r,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rfl

def locate {owner keys hash rootId src who} {live : SettlementAtomicity.Ledger} {claim : Claim Digest} {row} (n : NativeCreditWire.Amount)
    (dest : owner who = .hidden who)
    (body : claim.body = NativeCreditWire.body src who n.val)
    (proof : Admitted symbolic live.leaves claim.action)
    (prepared : MixedNative.row symbolic keys hash rootId claim.action = some row) :
    Located owner keys hash live who (input owner src claim.position n) row := by
  let p : Publication := ⟨claim.body,claim.randomness⟩
  refine ⟨p,SpendBinding.symbolic_member_leaf proof,?_,row_nullifier prepared⟩
  change classify owner (SpendBinding.publication claim.body claim.randomness) = _
  rw [body,PublicationAlignment.classify_native,dest]
  rfl

theorem Located.available {owner keys hash live s payer i row} {t : Settlement.PrivateValue.Terms}
    (o : Located owner keys hash live payer i row) (prior : Aligned owner keys hash live s)
    (same : t.payer = payer) (fresh : row.1 ∉ live.spent) :
    Settlement.PrivateValue.Available s t i := by
  refine ⟨?_,?_⟩
  · simpa [Settlement.PrivateValue.Input.credit,same] using PublicationAlignment.native_at prior o.placed o.native
  · intro used
    obtain ⟨q,placed,spent⟩ := prior.spent _ used
    have eq := congrArg PublicationIdentity.opening (Option.some.inj (placed.symm.trans o.placed))
    simp only [PublicationIdentity.opening_commitment,Option.some.injEq] at eq
    subst q
    exact fresh (o.binding.symm ▸ spent)

theorem Located.separate {owner keys hash live payer a b x y}
    (l : Located owner keys hash live payer a x) (r : Located owner keys hash live payer b y)
    (different : x.1 ≠ y.1) : a.position ≠ b.position := by
  intro eq
  have leaf := l.placed
  rw [eq] at leaf
  have pubEq := congrArg PublicationIdentity.opening (Option.some.inj (leaf.symm.trans r.placed))
  simp only [PublicationIdentity.opening_commitment,Option.some.injEq] at pubEq
  exact different (by rw [l.binding,r.binding,pubEq,eq])

theorem main_delta {owner keys hash live d s t a b x y}
    (l : Located owner keys hash live t.payer a x) (r : Located owner keys hash live t.payer b y)
    (first : x ∈ d.spends) (second : y ∈ d.spends)
    (gaps : (logSuffix d).map (classify owner) = List.replicate 3 none) :
    PrivateAccountHistory.LayoutDelta owner keys hash live d s (Settlement.PrivateValue.main s t a b) := by
  constructor
  · change s.layout ++ List.replicate 3 none = _
    rw [gaps]
  · intro pos old
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem old)
  · intro pos seen
    change pos ∈ insert b.position (insert a.position s.spent) at seen
    rcases Finset.mem_insert.mp seen with rfl | rest
    · exact .inr ⟨r.pub,_,y,r.placed,r.native,second,r.binding⟩
    rcases Finset.mem_insert.mp rest with rfl | old
    · exact .inr ⟨l.pub,_,x,l.placed,l.native,first,l.binding⟩
    · exact .inl old

theorem fallback_delta {owner keys hash live d s t}
    (gaps : (logSuffix d).map (classify owner) = List.replicate 1 none) :
    PrivateAccountHistory.LayoutDelta owner keys hash live d s (Settlement.PrivateValue.fallback s t) := by
  exact ⟨by change s.layout ++ List.replicate 1 none = _; rw [gaps],fun _ h => h,fun _ h => Or.inl h⟩

end LEE.V041.MixedNativeRefinement
