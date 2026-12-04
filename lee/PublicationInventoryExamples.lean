import PublicationInventory

/-! # Duplicate bodies in a mixed physical commitment log -/
set_option autoImplicit false
namespace LEE.Settlement.PublicationInventory.Examples
open Value (Credit Holding Funds Step)

inductive Leaf where
  | note (owner : Nat)
  | otherMessage (payload : Nat)
  | native (credit : Credit Nat)

private def classify : Leaf → Option (Credit Nat)
  | .native c => some c
  | .note _ | .otherMessage _ => none

private abbrev source : Holding Nat := .public 4
private abbrev receiver : Holding Nat := .hidden 9
private def body : Credit Nat := ⟨source,receiver,7⟩
private def authorized (h : Holding Nat) : Prop := h = source
private noncomputable def seven : Funds Nat := Finsupp.single source 7
private noncomputable def start : State Nat :=
  ⟨seven + seven,[Leaf.note 20,.otherMessage 200].map classify,∅⟩
private noncomputable def first : State Nat := defer start seven body
private noncomputable def moreLeaves : State Nat := addGaps first 2
private noncomputable def both : State Nat := defer moreLeaves 0 body
private noncomputable def laterSpent : State Nat := redeem both 5 body
private noncomputable def allPaid : State Nat := redeem laterSpent 2 body

/-- The second funded publication has the very same native body as the first.
Its physical position is 5 and its new compact slot is 1. -/
theorem both_issued :
    Step authorized (project start) (.transfer .deferred source receiver 7) (project first) ∧
    project moreLeaves = project first ∧
    Step authorized (project moreLeaves) (.transfer .deferred source receiver 7) (project both) ∧
    both.layout = [Leaf.note 20,.otherMessage 200,.native body,.note 21,.otherMessage 300,.native body].map classify ∧
    locate both.layout 2 = some (0,body) ∧ locate both.layout 5 = some (1,body) := by
  have clean : start.Valid := by intro p mem; simp [start] at mem
  have firstValid := valid_defer seven body clean
  refine ⟨settle_defer (c := body) (free := seven) (grant := authorized) clean rfl rfl,
    project_addGaps ..,?_,rfl,rfl,rfl⟩
  apply settle_defer (c := body) (free := 0) (grant := authorized) (valid_addGaps first 2 firstValid) rfl
  exact (zero_add seven).symm

/-- Redeem the later occurrence first. Its tombstone leaves the earlier
position at rank zero. Both transfers credit the same recipient exactly once. -/
theorem redeemed_out_of_order :
    claim? both 5 = some laterSpent ∧ claim? laterSpent 5 = none ∧
    (project laterSpent).slots = [some body,none] ∧
    Step authorized (project both) (.claim 1) (project laterSpent) ∧
    claim? laterSpent 2 = some allPaid ∧ Step authorized (project laterSpent) (.claim 0) (project allPaid) ∧
    (project allPaid).slots = [none,none] ∧ allPaid.funds receiver = 14 ∧
    allPaid.funds source = 0 := by
  refine ⟨rfl,rfl,rfl,settle_claim (s := both) (pos := 5) (c := body) rfl (by decide),rfl,
    settle_claim (s := laterSpent) (pos := 2) (c := body) rfl (by decide),rfl,?_,?_⟩
  all_goals simp [allPaid,laterSpent,redeem,both,defer,body,receiver,source,Finsupp.single_apply]

/-- Using compact index 1 as an external claim would target an unrelated
publication. Raw rank at physical 1 happens to be zero, an enabled compact
credit, but neither that unrelated publication nor an unallocated leaf pays. -/
theorem gap_or_missing_refused :
    rank both.layout 1 = 0 ∧ claim? both 1 = none ∧ claim? both 0 = none ∧ claim? both 6 = none ∧
    (∃ out, Step authorized (project both) (.claim (rank both.layout 1)) out) :=
  ⟨rfl,rfl,rfl,rfl,Value.claim_enabled_iff.mpr ⟨body,rfl⟩⟩

/-- A "spent" marker for an unallocated future position would tombstone a new
credit at issuance. The append theorem's validity condition excludes it. -/
theorem future_spend_breaks_append :
    let poisoned := {start with spent := {2}}
    ¬ poisoned.Valid ∧ (project (defer poisoned seven body)).slots = [none] := by
  dsimp only
  refine ⟨?_,rfl⟩
  intro valid
  obtain ⟨_,found⟩ := valid 2 (by decide)
  cases found

end LEE.Settlement.PublicationInventory.Examples
