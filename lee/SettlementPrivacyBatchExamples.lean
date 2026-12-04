import SettlementPrivacyBatchCoupling

/-! # Two independent byte sorts, with a visible payer and recovery link -/
set_option autoImplicit false
namespace LEE.SettlementPrivacy.Batch.Examples

private abbrev labels := inputEncoding

private def first : Action := ⟨⟨0,0⟩,0,0,0,11⟩
private def second : Action := ⟨⟨1,1⟩,0,0,0,22⟩

/-- Second account first in witness order. Its recovery reuses its note's KEM
input; its fee-only post differs from both ordinary commitments. -/
private def proof : Proof 1 :=
  ⟨fun j => if j = 0 then second else first, ⟨second.owner,1,second.ephemeral⟩, some (0,1)⟩

private def run : History 1 1 := fun _ => proof

private def swapBytes (x y : Input) : Input ↪ Nat :=
  labels.trans (Equiv.swap (labels x) (labels y)).toEmbedding

private theorem sorted_two (k : Fin 2 → Nat) (j : Fin 2) :
    sortedIndex k j = (if k 0 ≤ k 1 then j else if j = 0 then 1 else 0) := by
  have range : List.finRange 2 = [0,1] := rfl
  have sort : ([0,1] : List (Fin 2)).mergeSort (fun i j => decide (k i ≤ k j)) =
      (if k 0 ≤ k 1 then [0,1] else [1,0]) := by
    rw [List.mergeSort.eq_3 (fun i j => decide (k i ≤ k j)) 0 1 []]
    change List.merge (List.mergeSort [0] (fun i j => decide (k i ≤ k j)))
      (List.mergeSort [1] (fun i j => decide (k i ≤ k j))) (fun i j => decide (k i ≤ k j)) = _
    by_cases order : k 0 ≤ k 1 <;> simp [List.merge,order]
  have split (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  rcases split j with rfl | rfl <;> by_cases order : k 0 ≤ k 1 <;>
    simp [sortedIndex,range,sort,order]

private theorem split (i : Fin 2) : i = 0 ∨ i = 1 := by omega

theorem admitted : Admitted run := by
  intro i
  constructor <;> intro a b eq <;> rcases split a with rfl | rfl <;> rcases split b with rfl | rfl <;> first | rfl | simp [Function.comp_def,run,proof,first,second,Action.spend,Action.commitment] at eq

local macro "computeRows" : tactic =>
  `(tactic| (simp only [observe,run,render,spendAt,commitAt,sorted_two]; decide))

/-- Exchanging just two nullifier bytes reverses the exposed literal anchors.
The semantic aliases and the accounts do not change. No renaming of opaque
labels after sorting can fix the public root at position zero. -/
theorem swapping_nullifiers_distinguishes :
    ((observe labels run 0).rows 0).root = 11 ∧
    ((observe (swapBytes first.spend second.spend) run 0).rows 0).root = 22 ∧
    ¬ Equivalent (observe labels run) (observe (swapBytes first.spend second.spend) run) := by
  refine ⟨by computeRows,by computeRows,?_⟩
  intro same
  exact (by computeRows : ((observe labels run 0).rows 0).root ≠
    ((observe (swapBytes first.spend second.spend) run 0).rows 0).root) (same.1 0 0)

/-- The two successor bytes now belong to opposite source actions. Sorting
commitments alone gives the same rows byte for byte. The main payer nullifier,
root and reused recovery epk remain linked to the second account's row. -/
theorem exchanging_commitment_grouping_is_hidden :
    let alt := swapBytes first.commitment second.commitment
    let out := render proof labels
    labels first.commitment = alt second.commitment ∧
    labels first.commitment ≠ alt first.commitment ∧
    render proof alt = out ∧
    out.recoveryEpk = (out.rows 1).mainEpk ∧
    out.fallback.map FeeRow.nullifier = some (out.rows 1).nullifier ∧
    out.fallback.map FeeRow.root = some (out.rows 1).root := by
  refine ⟨by decide,by decide,?_,by computeRows,by computeRows,by computeRows⟩
  unfold render
  congr 1
  · funext j
    rcases split j with rfl | rfl <;> computeRows

/-- Two serial proof journals, each containing two different accounts and a
designated payer. The two recovery openings and secrets are fresh. In the
alternative history only the later recipient is changed. -/
def challenge (different : Bool) (i : Fin 2) : Proof 1 :=
  ⟨fun j =>
     let a := if j = 0 then second else first
     {a with predecessor := i.val, successor := i.val, ephemeral := i.val},
   ⟨if different && i.val == 1 then first.owner else second.owner,i.val + 1,i.val + 2⟩,
   some (0,i.val + 3)⟩

private theorem challenge_admitted (d : Bool) : Admitted (challenge d) := by
  intro i
  constructor <;> intro a b eq <;> rcases split a with rfl | rfl <;> rcases split b with rfl | rfl <;>
    first | rfl | simp [Function.comp_def,challenge,first,second,Action.spend,Action.commitment] at eq

theorem challenge_matched : Matched (challenge false) (challenge true) := by
  let perm : Equiv.Perm Input :=
    (Equiv.swap (.blinded second.owner 2) (.blinded first.owner 2)).trans
      (Equiv.swap (.kem second.owner.viewingKey 3) (.kem first.owner.viewingKey 3))
  have origin (s : Slot 2 1) :
      perm (primitive (challenge false s.1) s.2) = primitive (challenge true s.1) s.2 := by
    obtain ⟨i,c⟩ := s
    rcases split i with rfl | rfl <;> cases c <;>
      (try rename_i j; rcases split j with rfl | rfl) <;> decide +revert
  refine ⟨fun _ _ => rfl,fun _ => rfl,?_⟩
  intro x y
  rw [← origin x,← origin y,perm.injective.eq_iff]

/-- A later fresh address opening can deliberately repeat a prior note's KEM
input. This is observable across proofs even though neither *current* main
note shares the recovery epk. The earlier payer's root and nullifier stay linked. -/
theorem prior_encapsulation_is_linkable :
    let older := render (challenge false 0) labels
    let laterProof := {challenge false 1 with recovery := ⟨second.owner,2,0⟩}
    let later := render laterProof labels
    older.recoveryAddress ≠ later.recoveryAddress ∧
    (older.rows 1).mainEpk = later.recoveryEpk ∧
    (later.rows 0).mainEpk ≠ later.recoveryEpk ∧ (later.rows 1).mainEpk ≠ later.recoveryEpk ∧
    older.fallback.map FeeRow.nullifier = some (older.rows 1).nullifier ∧
    older.fallback.map FeeRow.root = some (older.rows 1).root := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> computeRows

/-- For every assignment of primitive bytes, two fresh presentations of the
same receiver can produce exactly the bytes of presentations of different
receivers. Each history has two proofs with two distinct real spends each. -/
theorem fresh_receiver_choice (a : Input ↪ Nat) :
    Admitted (challenge false) ∧ Admitted (challenge true) ∧
    (challenge false 0).recovery.receiver = (challenge false 1).recovery.receiver ∧
    (challenge true 0).recovery.receiver ≠ (challenge true 1).recovery.receiver ∧
    (∃ b : Input ↪ Nat, observe a (challenge false) = observe b (challenge true)) :=
  ⟨challenge_admitted _,challenge_admitted _,rfl,by decide,couple_before_sort _ _ challenge_matched a⟩

end LEE.SettlementPrivacy.Batch.Examples
