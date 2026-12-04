import SettlementAtomicity
import Mathlib.Data.List.Forall2

/-! # Spent-object safety across selected settlement outcomes

Evidence opens a selected nullifier/root row. Its object is the predecessor or
publication occurrence actually spent. New commitments are independently sorted
in the release journal and play no part in identifying this object.
-/
set_option autoImplicit false
namespace LEE.V041.SettlementSpend
open SpendBinding

def anchor {D : Type} (h : Hashing D) : Action D → Option D
  | .account (.init _ root) | .dummy _ root => some root
  | .account (.update who pre n path) => checkPath h (.account who pre) n path
  | .message body rho n path => checkPath h (publication body rho) n path

/-- The opening binds both coordinates of a selected release row. An admitted
root comes from some prefix of this branch. The nullifier is computed from the
private action, independently of the successor commitment at the same row. -/
def OpensRow {D : Type} (h : Hashing D) (keys : Nat → Nat) (hash : Preimage → Nat)
    (rootId : D → Nat) (leaves : List Commitment) (a : Action D) (row : Nat × Nat) : Prop :=
  ∃ r, anchor h a = some r ∧ KnownRoot h leaves r ∧ row = (hash (a.preimage keys), rootId r)

abbrev Opens {D : Type} (h : Hashing D) (keys : Nat → Nat) (hash : Preimage → Nat)
    (rootId : D → Nat) (leaves : List Commitment) :=
  List.Forall₂ (OpensRow h keys hash rootId leaves)

private theorem OpensRow.admitted {D : Type} {h : Hashing D} {keys hash rootId leaves}
    {a : Action D} {row} (checked : OpensRow h keys hash rootId leaves a row) : Admitted h leaves a := by
  obtain ⟨r, path, known, _⟩ := checked
  cases a with
  | account input =>
    cases input with
    | init => cases path; exact known
    | update => exact ⟨_,path,known⟩
  | message => exact ⟨_,path,known⟩
  | dummy => cases path; exact known

private theorem opened {D : Type} {h : Hashing D} {keys hash rootId leaves acts rows}
    (checked : Opens h keys hash rootId leaves acts rows) :
    acts.map (fun a => hash (a.preimage keys)) = rows.map Prod.fst ∧
      ∀ a ∈ acts, Admitted h leaves a := by
  induction checked with
  | nil => exact ⟨rfl,by simp⟩
  | cons head _ ih =>
    have admissible := head.admitted
    obtain ⟨r, _, _, rfl⟩ := head
    exact ⟨congrArg (List.cons _) ih.1, fun a mem =>
      (List.mem_cons.mp mem).elim (fun eq => eq ▸ admissible) (ih.2 a)⟩

private theorem extend {D : Type} {h : Hashing D} {keys hash rootId}
    {pre base past} (prior : History h keys hash base past pre) {acts rows}
    (checked : Opens h keys hash rootId pre.log acts rows) (extra : List Commitment)
    (unique : (rows.map Prod.fst).Nodup) (fresh : ∀ n ∈ rows.map Prod.fst, n ∉ pre.spent) :
    History h keys hash base (acts ++ past) ⟨pre.log ++ extra, rows.map Prod.fst ++ pre.spent⟩ := by
  obtain ⟨same, evidence⟩ := opened checked
  rw [← same] at unique fresh ⊢
  exact History.commit prior acts extra evidence unique fresh

open SettlementAtomicity (Ledger Diff Fault applyDiff)
open LEE.Settlement (Outcome)

def resources (s : Ledger) : SpendBinding.State Nat := ⟨s.leaves, s.spent⟩

/-- The only proof-soundness premise supplies openings for the rows in the
selected, applied diff. A rejected transaction or failed apply commits no
spend witnesses. Selection may include any mix of main and fallback branches. -/
inductive Batch {D : Type} (h : Hashing D) (keys : Nat → Nat) (hash : Preimage → Nat)
    (rootId : D → Nat) (rootOf : List Commitment → Nat) (s : Ledger) (selected : Outcome Fault Diff) :
    List (Action D) → Ledger → Prop where
  | rejected : selected.value? = none → Batch h keys hash rootId rootOf s selected [] s
  | failed {d e} : selected.value? = some d → applyDiff rootOf s d = .error e →
      Batch h keys hash rootId rootOf s selected [] s
  | applied {d final events inputs} : selected.value? = some d →
      applyDiff rootOf s d = .ok (final,events) → Opens h keys hash rootId s.leaves inputs d.spends →
      Batch h keys hash rootId rootOf s selected inputs final

/-- The attempted decisions and the applied witness trace are both retained,
newest first, so a fallback can spend a payer without recording discarded inputs. -/
inductive Trace {D : Type} (h : Hashing D) (keys : Nat → Nat) (hash : Preimage → Nat)
    (rootId : D → Nat) (rootOf : List Commitment → Nat) (start : Ledger) :
    List (Outcome Fault Diff) → List (Action D) → Ledger → Prop where
  | initial : Trace h keys hash rootId rootOf start [] [] start
  | next {choices past s selected now t} : Trace h keys hash rootId rootOf start choices past s →
      Batch h keys hash rootId rootOf s selected now t →
      Trace h keys hash rootId rootOf start (selected :: choices) (now ++ past) t

/-- A rejected receipt has no durable spend. For a committed receipt the
circuit must supply an opening for every selected nullifier and root. -/
def Witnesses {D : Type} (h : Hashing D) (keys : Nat → Nat) (hash : Preimage → Nat)
    (rootId : D → Nat) (s : Ledger) (chosen : Outcome Fault Diff)
    (out : Outcome Fault (Ledger × List Nat)) (acts : List (Action D)) : Prop :=
  match out.value? with
  | none => acts = []
  | some _ => ∃ d, chosen.value? = some d ∧ Opens h keys hash rootId s.leaves acts d.spends

theorem batch_of_application {D : Type} {h : Hashing D} {keys hash rootId rootOf s chosen out acts}
    (app : SettlementAtomicity.Application rootOf s chosen out)
    (evidence : Witnesses h keys hash rootId s chosen out acts) :
    Batch h keys hash rootId rootOf s chosen acts (SettlementAtomicity.durable s out) := by
  cases app with
  | rejected => subst_vars; exact .rejected rfl
  | main ok | reverted ok =>
    obtain ⟨d,chosen,bindings⟩ := evidence
    cases chosen
    exact .applied rfl (SettlementAtomicity.apply_ok_iff.mpr ok) bindings
  | mainRejected fault | revertRejected fault =>
    change acts = [] at evidence
    subst acts
    exact .failed rfl (SettlementAtomicity.apply_error_iff.mpr fault)

/-- Run the release selector on its validation head and apply its choice on
the live head. With proof openings, its actual durable state and spends
extend the history even when application of a validated candidate fails. -/
theorem Trace.record_settlement {D : Type} {h : Hashing D} {keys hash rootId rootOf start choices past live now}
    (prior : Trace h keys hash rootId rootOf start choices past live)
    (validation : Ledger) (replay : SettlementAtomicity.Replay) (tx : SettlementAtomicity.Tx)
    (evidence : Witnesses h keys hash rootId live (SettlementAtomicity.select validation replay tx)
      (SettlementAtomicity.settle rootOf validation live replay tx) now) :
    Trace h keys hash rootId rootOf start (SettlementAtomicity.select validation replay tx :: choices)
      (now ++ past) (SettlementAtomicity.durable live (SettlementAtomicity.settle rootOf validation live replay tx)) :=
  .next prior (batch_of_application (SettlementAtomicity.application_iff.mp rfl) evidence)

theorem Trace.toSpendHistory {D : Type} {h : Hashing D} {keys hash rootId rootOf start choices acts final}
    (run : Trace h keys hash rootId rootOf start choices acts final) :
    History h keys hash (resources start) acts (resources final) := by
  induction run with
  | initial => exact .start
  | @next choices past s selected now t _ batch ih =>
    cases batch with
    | rejected | failed => exact ih
    | @applied d f events inputs _ accepted evidence =>
      have facts := SettlementAtomicity.apply_ok_iff.mp accepted
      obtain ⟨unique, unused⟩ := SettlementAtomicity.preflight_spends facts.checked
      have fresh (n) (mem : n ∈ d.spends.map Prod.fst) : n ∉ s.spent := by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
        exact (unused p hp).1
      have extended := extend ih evidence (SettlementAtomicity.logSuffix d) unique fresh
      simpa only [resources, ← facts.leaves, ← facts.spent] using extended

/-- One failed proof of object binding on the branch is necessary for a
double spend, including when one of the applied spends belongs to a fallback. -/
theorem at_most_once_or_collision {D : Type} {h : Hashing D} {keys hash rootId rootOf start choices acts final}
    (run : Trace h keys hash rootId rootOf start choices acts final) :
    (acts.filterMap Action.resource).Nodup ∨ ∃ a ∈ acts, a.conflict h final.leaves :=
  SpendBinding.at_most_once_or_collision run.toSpendHistory

theorem symbolic_safety {keys hash rootId rootOf start choices acts final}
    (run : Trace symbolic keys hash rootId rootOf start choices acts final) :
    (acts.filterMap Action.resource).Nodup :=
  SpendBinding.at_most_once_per_object run.toSpendHistory

end LEE.V041.SettlementSpend
