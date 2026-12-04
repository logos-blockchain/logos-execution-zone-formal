import SettlementPrivacyProbability
import SettlementPrivacyBatchExamples

/-! # Fresh recovery and deliberate KEM reuse under finite uniform sampling -/
set_option autoImplicit false
noncomputable section
namespace LEE.SettlementPrivacy.Batch.Probability.Examples

open LEE.SettlementPrivacy.Batch.Examples (challenge challenge_matched)

/-- Twenty is a concrete common pool bound for two proofs of two real actions.
It counts ten field occurrences per proof, including repeated names. -/
theorem room (h : History 2 1) : (inputs h).card ≤ 20 :=
  (card_le_slots h).trans (by decide)

/-- The first two-proof history presents one receiver twice, the second
presents different receivers. The complete projected journals have identical
laws for a finite 20-label pool, including the independently sorted fields. -/
theorem fresh_receiver_law :
    (challenge false 0).recovery.receiver = (challenge false 1).recovery.receiver ∧
    (challenge true 0).recovery.receiver ≠ (challenge true 1).recovery.receiver ∧
    journalLaw (challenge false) 20 (room _) = journalLaw (challenge true) 20 (room _) :=
  ⟨rfl,by decide,matched_law _ _ challenge_matched _⟩

/-- Reuse only the recovery secret in the later proof. The alternative keeps
the same receiver, two distinct openings, main actions, and fallbacks. -/
private def reuse (i : Fin 2) : Proof 1 :=
  let p := challenge false i
  {p with recovery := {p.recovery with ephemeral := (challenge false 0).recovery.ephemeral}}

private def repeated : Set (Fin 2 → Journal 1) := {v | (v 0).recoveryEpk = (v 1).recoveryEpk}

/-- A public equality test between the two recovery epks succeeds surely
under reuse and with probability zero for two fresh primitive inputs. -/
theorem reuse_event_one_vs_zero :
    (reuse 0).recovery.opening ≠ (reuse 1).recovery.opening ∧
    (journalLaw reuse 20 (room _)).toOuterMeasure repeated = 1 ∧
    (journalLaw (challenge false) 20 (room _)).toOuterMeasure repeated = 0 := by
  refine ⟨by decide,(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_,
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_⟩
  · intro v hv
    obtain ⟨draw,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    rfl
  · apply Set.disjoint_left.mpr
    intro v hv equal
    obtain ⟨draw,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    have inputsEqual := (allocate draw).injective equal
    exact (by decide : primitive (challenge false 0) .recoveryEpk ≠
      primitive (challenge false 1) .recoveryEpk) inputsEqual

end LEE.SettlementPrivacy.Batch.Probability.Examples
