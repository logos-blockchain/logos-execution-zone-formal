import SettlementValue

/-! # Physical commitment positions and the native inventory

A layout has one entry per physical leaf. A note or unrelated publication
occupies a position with no native credit. A classified native publication
keeps its committed body forever. A separate set records consumed physical
positions. The compact inventory includes one slot per native occurrence,
including a tombstone for a spent occurrence.
-/
set_option autoImplicit false
namespace LEE.Settlement.PublicationInventory
open Value (Inventory Funds Credit Holding Step)

variable {A : Type}

structure State (A : Type) where
  funds : Funds A
  layout : List (Option (Credit A))
  spent : Finset Nat

def State.Valid (s : State A) : Prop :=
  ∀ p ∈ s.spent, ∃ c, s.layout[p]? = some (some c)

/-- The rank counts native occurrences strictly before a physical position. -/
def rank {X : Type} (layout : List (Option X)) (pos : Nat) := ((layout.take pos).filterMap id).length

private def compactFrom (spent : Finset Nat) : Nat → List (Option (Credit A)) → List (Option (Credit A))
  | _, [] => []
  | off, none :: tail => compactFrom spent (off+1) tail
  | off, some c :: tail => (if off ∈ spent then none else some c) :: compactFrom spent (off+1) tail

def project (s : State A) : Inventory A := ⟨s.funds, compactFrom s.spent 0 s.layout⟩

theorem rank_strict {X : Type} {layout : List (Option X)} {i j : Nat} {c : X}
    (found : layout[i]? = some (some c)) (lt : i < j) : rank layout i < rank layout j := by
  induction layout generalizing i j with
  | nil => simp at found
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => cases found; simp [rank]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have rec := ih (i := i) (j := j) found (by omega)
        cases x <;> simpa [rank] using rec

/-- The embedding is injective even for identical bodies at different leaves. -/
theorem rank_injective_on_native {X : Type} {layout : List (Option X)} {i j : Nat} {a b : X}
    (left : layout[i]? = some (some a)) (right : layout[j]? = some (some b))
    (eq : rank layout i = rank layout j) : i = j := by
  by_contra bad
  rcases Nat.lt_or_gt_of_ne bad with lt | gt
  · have := rank_strict left lt; omega
  · have := rank_strict right gt; omega

theorem rank_append {X : Type} {layout : List (Option X)} (suffix : List (Option X))
    {p : Nat} (within : p ≤ layout.length) : rank (layout ++ suffix) p = rank layout p := by
  simp [rank,List.take_append_of_le_length within]

private theorem slot_at {layout : List (Option (Credit A))} {p : Nat} {c}
    (found : layout[p]? = some (some c)) (spent : Finset Nat) (off : Nat) :
    (compactFrom spent off layout)[rank layout p]? =
      some (if off+p ∈ spent then none else some c) := by
  induction layout generalizing off p with
  | nil => simp at found
  | cons x xs ih =>
    cases p with
    | zero => cases found; simp [rank,compactFrom]
    | succ p =>
      have rec := ih (p := p) found (off+1)
      rw [show off+1+p = off+(p+1) by omega] at rec
      cases x <;> simpa [rank,compactFrom] using rec

theorem project_slot {s : State A} {pos : Nat} {c} (found : s.layout[pos]? = some (some c)) :
    (project s).slots[rank s.layout pos]? = some (if pos ∈ s.spent then none else some c) := by
  simpa [project] using slot_at found s.spent 0

private theorem compact_append (spent : Finset Nat) (off : Nat) (xs ys : List (Option (Credit A))) :
    compactFrom spent off (xs ++ ys) =
      compactFrom spent off xs ++ compactFrom spent (off + xs.length) ys := by
  induction xs generalizing off with
  | nil => simp [compactFrom]
  | cons x xs ih =>
    cases x <;> simp [compactFrom,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem compact_fresh (spent : Finset Nat) (off : Nat) (xs : List (Option (Credit A)))
    (fresh : ∀ i ∈ spent, i < off) :
    compactFrom spent off xs = (xs.filterMap id).map some := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    have later : ∀ i ∈ spent, i < off+1 := fun i hit => Nat.lt.step (fresh i hit)
    have free : off ∉ spent := fun hit => (Nat.lt_irrefl off) (fresh off hit)
    cases x <;> simp [compactFrom,free,ih (off+1) later]

/-- Arbitrary append with its classification supplied by the caller. All new
native slots start live because the spent set is confined to old leaves. -/
theorem project_append (s : State A) (suffix : List (Option (Credit A))) (valid : s.Valid) :
    project {s with layout := s.layout ++ suffix} =
    ⟨s.funds,(project s).slots ++ (suffix.filterMap id).map some⟩ := by
  have past : ∀ i ∈ s.spent, i < s.layout.length := by
    intro i hit
    obtain ⟨_,found⟩ := valid i hit
    exact (List.getElem?_eq_some_iff.mp found).choose
  simp [project,compact_append,compact_fresh s.spent s.layout.length suffix past]

theorem valid_append (s : State A) (suffix : List (Option (Credit A))) (valid : s.Valid) :
    ({s with layout := s.layout ++ suffix} : State A).Valid := by
  intro i hit
  obtain ⟨c,found⟩ := valid i hit
  exact ⟨c,by simpa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose] using found⟩

def addGaps (s : State A) (n : Nat) : State A := {s with layout := s.layout ++ List.replicate n none}

@[simp] theorem project_addGaps (s : State A) (n : Nat) : project (addGaps s n) = project s := by
  have noSlots (off : Nat) : compactFrom (A := A) s.spent off (List.replicate n none) = [] := by
    induction n generalizing off with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ,compactFrom] using ih (off+1)
  simp [addGaps, project, compact_append, noSlots]

theorem valid_addGaps (s : State A) (n : Nat) (valid : s.Valid) : (addGaps s n).Valid :=
  valid_append s _ valid

def defer (s : State A) (free : Funds A) (c : Credit A) : State A :=
  ⟨free,s.layout ++ [some c],s.spent⟩

theorem valid_defer {s : State A} (free : Funds A) (c : Credit A) (valid : s.Valid) :
    (defer s free c).Valid := valid_append s _ valid

theorem settle_defer {grant : Holding A → Prop} {s : State A} {free c} (valid : s.Valid)
    (auth : grant c.source) (funded : s.funds = free + Finsupp.single c.source c.amount) :
    Step grant (project s) (.transfer .deferred c.source c.target c.amount) (project (defer s free c)) := by
  have slots := congrArg Inventory.slots (project_append s [some c] valid)
  change Step grant ⟨s.funds,(project s).slots⟩ _ ⟨free,compactFrom s.spent 0 (s.layout ++ [some c])⟩
  rw [funded, show compactFrom s.spent 0 (s.layout ++ [some c]) = (project s).slots ++ [some c] from slots]
  exact .defer auth

/-- Resolving a physical index tests its classification first. The rank
alone cannot distinguish a gap from a later native occurrence. -/
def locate {X : Type} (layout : List (Option X)) (pos : Nat) : Option (Nat × X) :=
  (layout[pos]?.join).map fun c => (rank layout pos,c)

theorem locate_iff {X : Type} {layout : List (Option X)} {pos k : Nat} {c} :
    locate layout pos = some (k,c) ↔ layout[pos]? = some (some c) ∧ rank layout pos = k := by
  unfold locate
  cases h : layout[pos]? with
  | none => simp
  | some entry => cases entry <;> simp [and_comm]

private theorem compact_length (spent : Finset Nat) (off : Nat) (layout : List (Option (Credit A))) :
    (compactFrom spent off layout).length = (layout.filterMap id).length := by
  induction layout generalizing off with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [compactFrom,ih]

theorem slots_length (s : State A) : (project s).slots.length = (s.layout.filterMap id).length :=
  compact_length _ _ _

theorem locate_append_of_hit {X : Type} {layout : List (Option X)} {pos k : Nat} {c : X}
    (found : locate layout pos = some (k,c)) (suffix : List (Option X)) :
    locate (layout ++ suffix) pos = some (k,c) := by
  obtain ⟨entry,ranked⟩ := locate_iff.mp found
  have bound := (List.getElem?_eq_some_iff.mp entry).choose
  exact locate_iff.mpr ⟨by simpa [List.getElem?_append_left bound] using entry,
    (rank_append suffix bound.le).trans ranked⟩

theorem locate_defer (s : State A) (free : Funds A) (c : Credit A) :
    locate (defer s free c).layout s.layout.length = some ((project s).slots.length,c) := by
  apply locate_iff.mpr
  simp [defer, rank, slots_length]

private theorem locate_surj {X : Type} (layout : List (Option X)) (k : Nat)
    (within : k < (layout.filterMap id).length) : ∃ pos c, locate layout pos = some (k,c) := by
  induction layout generalizing k with
  | nil => simp at within
  | cons entry tail ih =>
    cases entry with
    | none =>
      obtain ⟨p,c,hit⟩ := ih k (by simpa using within)
      obtain ⟨found,eq⟩ := locate_iff.mp hit
      exact ⟨p+1,c,locate_iff.mpr ⟨found,by simpa [rank] using eq⟩⟩
    | some c =>
      cases k with
      | zero => exact ⟨0,c,rfl⟩
      | succ k =>
        obtain ⟨p,v,hit⟩ := ih k (by simpa using within)
        obtain ⟨found,eq⟩ := locate_iff.mp hit
        exact ⟨p+1,v,locate_iff.mpr ⟨found,by simp [rank] at eq ⊢; omega⟩⟩

/-- Every compact slot, including a spent one, resolves to one physical
native occurrence; `rank_injective_on_native` gives uniqueness. -/
theorem locate_of_slot {s : State A} {k v} (slot : (project s).slots[k]? = some v) :
    ∃ pos c, locate s.layout pos = some (k,c) := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  apply locate_surj
  simpa [project,compact_length] using lt

private theorem compact_past (spent : Finset Nat) (p off : Nat) (layout : List (Option (Credit A)))
    (past : p < off) : compactFrom (insert p spent) off layout = compactFrom spent off layout := by
  induction layout generalizing off with
  | nil => rfl
  | cons x xs ih =>
    have ne : off ≠ p := Nat.ne_of_gt past
    cases x <;> simp [compactFrom, ne, ih (off+1) (by omega)]

private theorem compact_spend (spent : Finset Nat) (off : Nat) (layout : List (Option (Credit A))) {k c}
    (found : layout[k]? = some (some c)) :
    compactFrom (insert (off+k) spent) off layout = (compactFrom spent off layout).set (rank layout k) none := by
  induction layout generalizing k off with
  | nil => simp at found
  | cons x xs ih =>
    cases k with
    | zero =>
      cases found
      simp [compactFrom,rank,compact_past spent off (off+1) xs (by omega)]
    | succ k =>
      have rec := ih (off+1) (k := k) found
      rw [show off+1+k = off+(k+1) by omega] at rec
      have ne : off ≠ off+(k+1) := by omega
      cases x <;> simp [compactFrom,rank,ne,rec]

noncomputable def redeem (s : State A) (pos : Nat) (c : Credit A) : State A :=
  {s with funds := s.funds + Finsupp.single c.target c.amount, spent := insert pos s.spent}

theorem valid_redeem {s : State A} {pos : Nat} {c} (valid : s.Valid) (found : s.layout[pos]? = some (some c)) :
    (redeem s pos c).Valid := by
  intro i mem
  rcases Finset.mem_insert.mp mem with rfl | old
  · exact ⟨c,found⟩
  · exact valid i old

theorem settle_claim {grant : Holding A → Prop} {s : State A} {pos : Nat} {c}
    (found : s.layout[pos]? = some (some c)) (fresh : pos ∉ s.spent) :
    Step grant (project s) (.claim (rank s.layout pos)) (project (redeem s pos c)) := by
  apply Value.claim_iff.mpr
  refine ⟨c,by simpa [fresh] using project_slot found,?_⟩
  have changed := compact_spend s.spent 0 s.layout found
  simpa [project,redeem] using changed

/-- An unsolicited physical claim at an unrelated leaf, unallocated index,
or previously consumed occurrence has no successor. -/
noncomputable def claim? (s : State A) (pos : Nat) : Option (State A) := do
  let (_,c) ← locate s.layout pos
  if pos ∈ s.spent then none else some (redeem s pos c)

theorem claim?_iff {s t : State A} {pos : Nat} : claim? s pos = some t ↔
    ∃ c, s.layout[pos]? = some (some c) ∧ pos ∉ s.spent ∧ t = redeem s pos c := by
  cases hit : locate s.layout pos with
  | none =>
    simp [claim?,hit]
    intro c found
    have someHit := locate_iff.mpr ⟨found,rfl⟩
    rw [hit] at someHit
    contradiction
  | some pair =>
    obtain ⟨k,c⟩ := pair
    obtain ⟨found,rfl⟩ := locate_iff.mp hit
    by_cases spent : pos ∈ s.spent <;> simp [claim?,hit,spent,found,eq_comm]

/-- Both directions compare the actual physical lookup and the independently
defined compact claim, including the full successor inventory and spent rejection. -/
theorem claim_commutes {grant : Holding A → Prop} {s : State A} {pos k : Nat} {c} {out : Inventory A}
    (hit : locate s.layout pos = some (k,c)) :
    (∃ t, claim? s pos = some t ∧ project t = out) ↔ Step grant (project s) (.claim k) out := by
  obtain ⟨found,rfl⟩ := locate_iff.mp hit
  constructor
  · rintro ⟨t,raw,rfl⟩
    obtain ⟨cr,atPos,fresh,rfl⟩ := claim?_iff.mp raw
    exact settle_claim atPos fresh
  · intro accepted
    obtain ⟨cr,live,target⟩ := Value.claim_iff.mp accepted
    rw [project_slot found] at live
    by_cases spent : pos ∈ s.spent
    · simp [spent] at live
    · simp [spent] at live
      subst cr
      have actual := Value.claim_iff.mp (settle_claim (grant := grant) found spent)
      obtain ⟨cr,slot,dst⟩ := actual
      rw [project_slot found] at slot
      simp [spent] at slot
      subst cr
      exact ⟨_,claim?_iff.mpr ⟨c,found,spent,rfl⟩,dst.trans target.symm⟩

/-- An immediate transfer, including reserve paid into fee custody, does not
allocate a publication position. -/
noncomputable def promote (s : State A) (free : Funds A) (c : Credit A) : State A :=
  {s with funds := free + Finsupp.single c.target c.amount}

theorem settle_promote {grant : Holding A → Prop} {s : State A} {free c}
    (auth : grant c.source) (funded : s.funds = free + Finsupp.single c.source c.amount) :
    Step grant (project s) (.transfer .promoted c.source c.target c.amount) (project (promote s free c)) := by
  change Step grant ⟨s.funds,(project s).slots⟩ _ ⟨_,(project s).slots⟩
  rw [funded]
  exact .promote auth

private theorem native_debit {grant : Holding A → Prop} {s t : Inventory A} {route src dst n}
    (move : Step grant s (.transfer route src dst n) t) :
    ∃ free, grant src ∧ s.funds = free + Finsupp.single src n ∧
      t = match route with
          | .promoted => ⟨free + Finsupp.single dst n,s.slots⟩
          | .deferred => ⟨free,s.slots ++ [some ⟨src,dst,n⟩]⟩ := by
  cases move with
  | promote permit | defer permit => exact ⟨_,permit,rfl,rfl⟩

/-- Every successful compact debit lifts to the same concrete debit on this
physical layout. Both immediate transfers and new, positioned credits retain
the entire projected successor. -/
theorem transfer_iff {grant : Holding A → Prop} {s : State A} {c : Credit A} {route out} (valid : s.Valid) :
    Step grant (project s) (.transfer route c.source c.target c.amount) out ↔
    ∃ free, grant c.source ∧ s.funds = free + Finsupp.single c.source c.amount ∧
      project (match route with | .promoted => promote s free c | .deferred => defer s free c) = out := by
  constructor
  · intro move
    obtain ⟨free,permit,funded,post⟩ := native_debit move
    refine ⟨free,permit,funded,?_⟩
    cases route with
    | promoted => exact post.symm
    | deferred =>
      have slots := congrArg Inventory.slots (project_append s [some c] valid)
      exact (congrArg (Inventory.mk free) slots).trans post.symm
  · rintro ⟨free,permit,funded,rfl⟩
    cases route with
    | promoted => exact settle_promote permit funded
    | deferred => exact settle_defer valid permit funded

end LEE.Settlement.PublicationInventory
