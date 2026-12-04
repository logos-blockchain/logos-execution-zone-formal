import SettlementPrivacyBatchCoupling
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fintype.Perm

/-! # Sampling primitive bytes without replacement

For a fixed finite history, each distinct symbolic primitive input is assigned
a different label in `Fin k`. All injections have equal mass. An occurrence of
an already queried primitive gets its previous label, even in a later proof.
The resulting observation uses the same renderer, independent byte sorts,
literal roots, fallback and recovery fields as the deterministic batch model.
The model assumes a single exchangeable collision-free pool for the projected
opaque fields. It supplies no cryptographic or sampling claim about Rust.
-/
set_option autoImplicit false
noncomputable section
namespace LEE.SettlementPrivacy.Batch.Probability

private def origin {n m : Nat} (h : History n m) (s : Slot n m) : Input := primitive (h s.1) s.2

/-- The finite set of primitive queries made in witness order, before sorting. -/
def inputs {n m : Nat} (h : History n m) : Finset Input :=
  (allSlots n m).toFinset.image (origin h)

abbrev Active {n m : Nat} (h : History n m) := {x // x ∈ inputs h}
abbrev Assignment {n m : Nat} (h : History n m) (k : Nat) := Active h ↪ Fin k

def atSlot {n m : Nat} (h : History n m) (s : Slot n m) : Active h :=
  ⟨origin h s, Finset.mem_image.mpr ⟨s,List.mem_toFinset.mpr (mem_allSlots s),rfl⟩⟩

private theorem atSlot_surjective {n m : Nat} (h : History n m) : Function.Surjective (atSlot h) := by
  rintro ⟨x,hx⟩
  obtain ⟨s,_,eq⟩ := Finset.mem_image.mp hx
  exact ⟨s,Subtype.ext eq⟩

/-- This bijection between primitive supports is fixed by the correspondence
of witness occurrences. It can be chosen before assigning any byte values. -/
theorem matched_inputs {n m : Nat} {h g : History n m} (matchWorlds : Matched h g) :
    ∃ e : Active h ≃ Active g, ∀ s, e (atSlot h s) = atSlot g s := by
  let rep (x : Active h) := (atSlot_surjective h x).choose
  have represented (x : Active h) : atSlot h (rep x) = x := (atSlot_surjective h x).choose_spec
  have same (x y : Slot n m) : atSlot h x = atSlot h y ↔ atSlot g x = atSlot g y := by
    simpa only [atSlot,Subtype.mk.injEq,origin] using matchWorlds.origins x y
  let f (x : Active h) := atSlot g (rep x)
  have acts (s : Slot n m) : f (atSlot h s) = atSlot g s := (same _ _).mp (represented _)
  have injective : Function.Injective f := by
    intro x y eq
    exact (represented x).symm.trans (((same _ _).mpr eq).trans (represented y))
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨s,rfl⟩ := atSlot_surjective g x
    exact ⟨atSlot h s,acts s⟩
  exact ⟨Equiv.ofBijective f ⟨injective,onto⟩,acts⟩

theorem matched_card {n m : Nat} {h g : History n m} (matchWorlds : Matched h g) :
    (inputs h).card = (inputs g).card := by
  obtain ⟨e,_⟩ := matched_inputs matchWorlds
  simpa using Fintype.card_congr e

/-- The renderer takes a globally injective name supply. Only the finite
queried support is sampled; all other inputs are placed outside the pool. -/
def allocate {n m k : Nat} {h : History n m} (draw : Assignment h k) : Input ↪ Nat :=
  let value (x : Input) := if hx : x ∈ inputs h then (draw ⟨x,hx⟩).val else k + inputEncoding x
  ⟨value,by
    intro x y eq
    by_cases hx : x ∈ inputs h <;> by_cases hy : y ∈ inputs h
    · simp [value,hx,hy] at eq
      exact congrArg Subtype.val (draw.injective (Fin.ext eq))
    · simp [value,hx,hy] at eq
      have := (draw ⟨x,hx⟩).isLt
      omega
    · simp [value,hx,hy] at eq
      have := (draw ⟨y,hy⟩).isLt
      omega
    · simpa [value,hx,hy] using eq⟩

private theorem allocate_slot {n m k : Nat} (h : History n m) (draw : Assignment h k) (s : Slot n m) :
    allocate draw (origin h s) = (draw (atSlot h s)).val := by
  have present : origin h s ∈ inputs h := (atSlot h s).property
  simp [allocate,present,atSlot]

theorem card_le_slots {n m : Nat} (h : History n m) : (inputs h).card ≤ (allSlots n m).length :=
  Finset.card_image_le.trans (List.toFinset_card_le _)

theorem nonempty_assignment {n m k : Nat} {h : History n m} (enough : (inputs h).card ≤ k) :
    Nonempty (Assignment h k) :=
  ⟨(Fintype.equivFin (Active h)).toEmbedding.trans (Fin.castLEEmb (by simpa using enough))⟩

/-- Sample each injection uniformly and then render the complete projected
journal history. A label-space size sufficient for the distinct inputs is necessary. -/
def journalLaw {n m : Nat} (h : History n m) (k : Nat) (enough : (inputs h).card ≤ k) :
    PMF (Fin n → Journal m) := by
  haveI := nonempty_assignment enough
  exact (PMF.uniformOfFintype (Assignment h k)).map fun draw => observe (allocate draw) h

theorem uniform_equiv {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  classical
  ext x
  simp only [PMF.map_apply,PMF.uniformOfFintype_apply,← e.symm_apply_eq,Fintype.card_congr e]
  rw [tsum_eq_single (e.symm x) (fun y hy => if_neg (Ne.symm hy))]
  simp

/-- Transporting each possible draw along the fixed source-support bijection
is a bijection of assignment spaces. The targeted byte values at each witness
occurrence agree *before* the two independent Rust-style sorts. -/
theorem matched_law {n m k : Nat} (h g : History n m) (matchWorlds : Matched h g)
    (enough : (inputs h).card ≤ k) :
    journalLaw h k enough = journalLaw g k ((matched_card matchWorlds).symm.trans_le enough) := by
  haveI := nonempty_assignment enough
  haveI := nonempty_assignment ((matched_card matchWorlds).symm.trans_le enough)
  obtain ⟨e,acts⟩ := matched_inputs matchWorlds
  let pairDraw := e.embeddingCongr (Equiv.refl (Fin k))
  have coupled (draw : Assignment h k) : observe (allocate draw) h = observe (allocate (pairDraw draw)) g := by
    funext i
    apply render_of_primitive_eq _ _ _ _ (matchWorlds.roots i) (matchWorlds.payers i)
    intro c
    change allocate draw (origin h (i,c)) = allocate (pairDraw draw) (origin g (i,c))
    simp only [allocate_slot,← acts]
    exact congrArg (fun x => (draw x).val) (e.symm_apply_apply _).symm
  unfold journalLaw
  rw [← uniform_equiv pairDraw,PMF.map_comp]
  exact congrArg (fun f => (PMF.uniformOfFintype (Assignment h k)).map f) (funext coupled)

/-- The probability of every exact projected journal sequence agrees. -/
theorem matched_observation {n m k : Nat} (h g : History n m) (matchWorlds : Matched h g)
    (enough : (inputs h).card ≤ k) (value : Fin n → Journal m) :
    journalLaw h k enough value =
    journalLaw g k ((matched_card matchWorlds).symm.trans_le enough) value :=
  congrArg (fun law : PMF (Fin n → Journal m) => law value) (matched_law h g matchWorlds enough)

/-- Any event on the complete projected histories has equal probability. -/
theorem matched_event {n m k : Nat} (h g : History n m) (matchWorlds : Matched h g)
    (enough : (inputs h).card ≤ k) (event : Set (Fin n → Journal m)) :
    (journalLaw h k enough).toOuterMeasure event =
    (journalLaw g k ((matched_card matchWorlds).symm.trans_le enough)).toOuterMeasure event :=
  congrArg (fun law => PMF.toOuterMeasure law event) (matched_law h g matchWorlds enough)

end LEE.SettlementPrivacy.Batch.Probability
