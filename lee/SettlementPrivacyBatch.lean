import SettlementPrivacy
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-! # Independent sorting in a projected proof journal

A finite history has a fixed positive number of real private actions per proof,
one blinded recovery, and an optional payer fallback supplied after eligibility checks.
At the tagged release,
`v0.4.1:lee/privacy_preserving_circuit/src/output.rs:132–146` the circuit independently sorts
commitment bytes and actions' nullifier bytes, then zip. Roots and main epks
follow the nullifier. Recovery and fallback were produced before those sorts.
Validation rejects equal nullifiers or equal commitments within the same proof
(`validated_state_diff/mod.rs:368–377`). Rust's unstable tie ordering is
therefore immaterial on proofs satisfying the two checked uniqueness conditions.

An injective allocator maps symbolic primitive inputs to ranks representing the
lexicographic order of byte strings, on the finite observed range. The observer
can compare *any* two projected opaque fields, including across proofs and types.
Literal roots form a separate public sort. Absolute byte values, distances
between ranks, external dictionaries, ciphertexts, padding, and ledger selection
are outside this observation. This idealizes collisions and gives no computational
claim about the sampled ranks of real hashes, addresses, or ML-KEM ciphertexts.
-/
set_option autoImplicit false
namespace LEE.SettlementPrivacy.Batch

/-- Predecessor and successor tags stand for the entire respective primitive
inputs (the successor includes nonce and account data). The ephemeral tag stands
for the derived secret. No hashing, key derivation, or membership check is performed. -/
structure Action where
  owner : Account
  predecessor : Nat
  successor : Nat
  ephemeral : Nat
  root : Nat

inductive Input where
  | spend (owner : Account) (predecessor : Nat)
  | commitment (owner : Account) (successor : Nat)
  | kem (viewingKey ephemeral : Nat)
  | blinded (receiver : Account) (opening : Nat)
  deriving DecidableEq

private def code : Input → Nat
  | .spend a p => Nat.pair 0 (Nat.pair a.spendKey (Nat.pair a.viewingKey p))
  | .commitment a p => Nat.pair 1 (Nat.pair a.spendKey (Nat.pair a.viewingKey p))
  | .kem v e => Nat.pair 2 (Nat.pair v e)
  | .blinded a o => Nat.pair 3 (Nat.pair a.spendKey (Nat.pair a.viewingKey o))

/-- A fixed injective coding of symbolic inputs, independent of any observer or draw. -/
def inputEncoding : Input ↪ Nat := ⟨code,by
  intro x y equal
  cases x <;> cases y <;> simp [code,Nat.pair_eq_pair] at equal
  all_goals (try cases_type Account); simp_all⟩

def Action.spend (a : Action) := Input.spend a.owner a.predecessor
def Action.commitment (a : Action) := Input.commitment a.owner a.successor
def Action.kem (a : Action) := Input.kem a.owner.viewingKey a.ephemeral

/-- A present fallback names its payer in witness order, and the fee-only
successor of that account. Its nullifier and root come from the payer's main action. -/
structure Proof (m : Nat) where
  actions : Fin (m+1) → Action
  recovery : Presentation
  fallback : Option (Fin (m+1) × Nat)

abbrev History (n m : Nat) := Fin n → Proof m

/-- Exactly the within-proof sort-key uniqueness requirements used here. -/
def Admitted {n m : Nat} (h : History n m) : Prop :=
  ∀ i, Function.Injective (Action.spend ∘ (h i).actions) ∧
       Function.Injective (Action.commitment ∘ (h i).actions)

structure Row where
  nullifier : Nat
  root : Nat
  mainEpk : Nat
  commitment : Nat
  deriving DecidableEq

structure FeeRow where
  nullifier : Nat
  root : Nat
  commitment : Nat
  deriving DecidableEq

structure Journal (m : Nat) where
  rows : Fin (m+1) → Row
  recoveryAddress : Nat
  recoveryEpk : Nat
  fallback : Option FeeRow

/-- Actual byte-key sorting on source row indices. Reading a row at the sorted
index preserves every field that travels with that sort key. -/
def sortedIndex {k : Nat} (bytes : Fin k → Nat) (pos : Fin k) : Fin k :=
  ((List.finRange k).mergeSort (fun i j => decide (bytes i ≤ bytes j)))[pos.val]'(by simp)

def spendAt {m : Nat} (p : Proof m) (allocate : Input ↪ Nat) (j : Fin (m+1)) :=
  p.actions (sortedIndex (fun i => allocate (p.actions i).spend) j)

def commitAt {m : Nat} (p : Proof m) (allocate : Input ↪ Nat) (j : Fin (m+1)) :=
  p.actions (sortedIndex (fun i => allocate (p.actions i).commitment) j)

def render {m : Nat} (p : Proof m) (allocate : Input ↪ Nat) : Journal m :=
  ⟨fun j =>
    let a := spendAt p allocate j
    ⟨allocate a.spend,a.root,allocate a.kem,allocate (commitAt p allocate j).commitment⟩,
   allocate (.blinded p.recovery.receiver p.recovery.opening),
   allocate (.kem p.recovery.receiver.viewingKey p.recovery.ephemeral),
   p.fallback.map fun (payer,post) =>
     let a := p.actions payer
     ⟨allocate a.spend, a.root, allocate (.commitment a.owner post)⟩⟩

def observe {n m : Nat} (allocate : Input ↪ Nat) (h : History n m) := fun i => render (h i) allocate

/-- Rename witness indices, including the designated payer. -/
def reindex {m : Nat} (p : Proof m) (σ : Equiv.Perm (Fin (m+1))) : Proof m :=
  ⟨p.actions ∘ σ,p.recovery,p.fallback.map fun (payer,post) => (σ.symm payer,post)⟩

private theorem key_at_sortedIndex {k : Nat} (key : Fin k → Nat) (j : Fin k) :
    key (sortedIndex key j) =
    ((List.ofFn key).mergeSort (fun x y => decide (x ≤ y)))[j.val]'(by simp) := by
  have mapped := List.map_mergeSort (f := key) (l := List.finRange k)
    (r := fun i j => decide (key i ≤ key j)) (s := fun x y => decide (x ≤ y)) (by intros; rfl)
  rw [← List.ofFn_eq_map] at mapped
  have readIdx := congrArg (fun l : List Nat => l[j.val]?) mapped
  simpa [sortedIndex,List.getElem?_eq_getElem, j.isLt] using readIdx

private theorem sortedIndex_reindex {k : Nat} (key : Fin k → Nat) (distinct : Function.Injective key)
    (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    σ (sortedIndex (key ∘ σ) j) = sortedIndex key j := by
  apply distinct
  change (key ∘ σ) (sortedIndex _ j) = key (sortedIndex _ j)
  rw [key_at_sortedIndex (key ∘ σ) j,key_at_sortedIndex key j]
  have sorted : (List.ofFn (key ∘ σ)).mergeSort (fun x y => decide (x ≤ y)) =
      (List.ofFn key).mergeSort (fun x y => decide (x ≤ y)) :=
    List.eq_of_perm_of_sorted (((List.mergeSort_perm _ _).trans (σ.ofFn_comp_perm key)).trans
      (List.mergeSort_perm _ _).symm) (List.sorted_mergeSort' (· ≤ ·) _) (List.sorted_mergeSort' (· ≤ ·) _)
  simp only [sorted]

/-- Any witness enumeration gives exactly the same projected bytes on
duplicate-free main spends and commitments, including the payer fallback. -/
theorem render_reindex {m : Nat} (p : Proof m) (a : Input ↪ Nat) (σ : Equiv.Perm (Fin (m+1)))
    (spends : Function.Injective (Action.spend ∘ p.actions))
    (commits : Function.Injective (Action.commitment ∘ p.actions)) :
    render (reindex p σ) a = render p a := by
  have sa (j : Fin (m+1)) : spendAt (reindex p σ) a j = spendAt p a j := by
    apply congrArg p.actions
    exact sortedIndex_reindex _ (a.injective.comp spends) σ j
  have ca (j : Fin (m+1)) : commitAt (reindex p σ) a j = commitAt p a j := by
    apply congrArg p.actions
    exact sortedIndex_reindex _ (a.injective.comp commits) σ j
  simp only [render,sa,ca]
  cases fee : p.fallback <;> simp [reindex,fee,Function.comp_def]

inductive Column (m : Nat) where
  | nf (j : Fin (m+1))
  | cm (j : Fin (m+1))
  | epk (j : Fin (m+1))
  | address | recoveryEpk | fallbackNf | fallbackCommitment
  deriving DecidableEq

abbrev Slot (n m : Nat) := Fin n × Column m

/-- Mask absent fee fields with the first public row. These total accessors
reveal no information about an absent payer or its fee-only successor. -/
private def read {m : Nat} (v : Journal m) : Column m → Nat
  | .nf j => (v.rows j).nullifier
  | .cm j => (v.rows j).commitment
  | .epk j => (v.rows j).mainEpk
  | .address => v.recoveryAddress
  | .recoveryEpk => v.recoveryEpk
  | .fallbackNf => (v.fallback.map FeeRow.nullifier).getD (v.rows 0).nullifier
  | .fallbackCommitment => (v.fallback.map FeeRow.commitment).getD (v.rows 0).commitment

/-- Semantic origin of an occurrence. Spend rank selects the owner of a root,
epk or spend; commitment rank selects a successor independently. A present
fallback refers directly to its designated payer in witness order. -/
private def source {m : Nat} (p : Proof m) (allocate : Input ↪ Nat) : Column m → Input
  | .nf j => (spendAt p allocate j).spend
  | .epk j => (spendAt p allocate j).kem
  | .cm j => (commitAt p allocate j).commitment
  | .address => .blinded p.recovery.receiver p.recovery.opening
  | .recoveryEpk => .kem p.recovery.receiver.viewingKey p.recovery.ephemeral
  | .fallbackNf => match p.fallback with
    | some (payer,_) => (p.actions payer).spend
    | none => (spendAt p allocate 0).spend
  | .fallbackCommitment => match p.fallback with
    | some (payer,post) => .commitment (p.actions payer).owner post
    | none => (commitAt p allocate 0).commitment

private theorem read_render {m : Nat} (p : Proof m) (allocate : Input ↪ Nat) (c : Column m) :
    read (render p allocate) c = allocate (source p allocate c) := by
  cases c <;> first | rfl | cases eq : p.fallback <;> simp [read,render,source,eq]

@[ext] structure Leakage (n m : Nat) where
  anchors : Fin n → Fin (m+1) → Nat
  feeAnchor : Fin n → Option Nat
  sameOrigin : Slot n m → Slot n m → Bool
  earlier : Slot n m → Slot n m → Bool

/-- Order coins determine the relative byte order of primitive outputs. The
semantic disclosure enumerates only roots and relations between input origins
in their *separate* rank orders. It supplies no absolute label, predecessor,
successor, original source order, or witness-level spend-to-commitment pairing. -/
def leakage {n m : Nat} (h : History n m) (orderCoins : Input ↪ Nat) : Leakage n m :=
  let origin := fun (s : Slot n m) => source (h s.1) orderCoins s.2
  ⟨fun i j => (spendAt (h i) orderCoins j).root,
   fun i => (h i).fallback.map fun f => ((h i).actions f.1).root,
   fun x y => decide (origin x = origin y),
   fun x y => decide (orderCoins (origin x) < orderCoins (origin y))⟩

private def columns (m : Nat) : List (Column m) :=
  (List.ofFn Column.nf ++ List.ofFn Column.cm ++ List.ofFn Column.epk) ++
    [.address,.recoveryEpk,.fallbackNf,.fallbackCommitment]

def allSlots (n m : Nat) : List (Slot n m) := (List.finRange n).flatMap fun i => (columns m).map (i,·)

theorem mem_allSlots {n m : Nat} (s : Slot n m) : s ∈ allSlots n m := by
  obtain ⟨i,c⟩ := s
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨c,?_,rfl⟩⟩
  cases c <;> simp only [columns,List.mem_append,List.mem_ofFn,List.mem_cons,List.not_mem_nil] <;> aesop

private def rank {n m : Nat} (l : Leakage n m) (s : Slot n m) :=
  ((allSlots n m).toFinset.filter fun a => l.earlier a s).card

/-- Allocate fresh opaque bytes in increasing order of each equivalence class.
A slot's rank counts all occurrences below it. Equal slots receive the same
name, and gaps in the proposed coin stream carry no observable meaning. -/
def simulate {n m : Nat} (l : Leakage n m) (coins : Nat ↪o Nat) (i : Fin n) : Journal m :=
  let label (c : Column m) := coins (rank l (i,c))
  ⟨fun j => ⟨label (.nf j),l.anchors i j,label (.epk j),label (.cm j)⟩,
   label .address,label .recoveryEpk,
   (l.feeAnchor i).map fun root => ⟨label .fallbackNf,root,label .fallbackCommitment⟩⟩

private def labelAt {n m : Nat} (v : Fin n → Journal m) (s : Slot n m) := read (v s.1) s.2

private theorem rank_lt_iff {n m : Nat} (h : History n m) (a : Input ↪ Nat) (x y : Slot n m) :
    rank (leakage h a) x < rank (leakage h a) y ↔
    labelAt (observe a h) x < labelAt (observe a h) y := by
  let value := labelAt (observe a h)
  have earlier (i j : Slot n m) : (leakage h a).earlier i j = decide (value i < value j) := by
    simp [leakage,value,labelAt,observe,read_render]
  simp only [rank, earlier]
  constructor
  · intro less
    by_contra! reversed
    have subset : ((allSlots n m).toFinset.filter fun i => decide (value i < value y)) ⊆
        ((allSlots n m).toFinset.filter fun i => decide (value i < value x)) := by
      intro i present
      simp only [Finset.mem_filter, decide_eq_true_eq] at present ⊢
      exact ⟨present.1,lt_of_lt_of_le present.2 reversed⟩
    exact (Nat.not_lt_of_ge (Finset.card_le_card subset)) less
  · intro lt
    apply Finset.card_lt_card
    constructor
    · intro i present
      simp only [Finset.mem_filter, decide_eq_true_eq] at present ⊢
      exact ⟨present.1,lt_trans present.2 lt⟩
    · intro contains
      have hasX : x ∈ ((allSlots n m).toFinset.filter fun i => decide (value i < value y)) := by
        simp [mem_allSlots,show value x < value y from lt]
      have impossible := contains hasX
      simp at impossible

private theorem rank_eq_iff {n m : Nat} (h : History n m) (a : Input ↪ Nat) (x y : Slot n m) :
    rank (leakage h a) x = rank (leakage h a) y ↔
    labelAt (observe a h) x = labelAt (observe a h) y := by
  have := rank_lt_iff h a x y
  have := rank_lt_iff h a y x
  omega

/-- The observer reads exact roots and fee presence, may compare every opaque
field, and has no distinguished opaque constants. A single permutation must
match all observed names while preserving their order on the observed support. -/
def Equivalent {n m : Nat} (v w : Fin n → Journal m) : Prop :=
  (∀ i j, ((v i).rows j).root = ((w i).rows j).root) ∧
  (∀ i, (v i).fallback.map FeeRow.root = (w i).fallback.map FeeRow.root) ∧
  (∃ π : Equiv.Perm Nat, ∀ s, π (labelAt v s) = labelAt w s) ∧
  ∀ x y, labelAt v x < labelAt v y ↔ labelAt w x < labelAt w y

private def measure {n m : Nat} (v : Fin n → Journal m) : Leakage n m :=
  ⟨fun i j => ((v i).rows j).root, fun i => (v i).fallback.map FeeRow.root,
   fun x y => decide (labelAt v x = labelAt v y),
   fun x y => decide (labelAt v x < labelAt v y)⟩

private theorem measure_observe {n m : Nat} (h : History n m) (a : Input ↪ Nat) :
    measure (observe a h) = leakage h a := by
  apply Leakage.ext
  · rfl
  · funext i
    cases f : (h i).fallback <;> simp [measure,observe,render,leakage,f]
  · funext x y
    simp [measure,labelAt,observe,read_render,leakage]
  · funext x y
    simp [measure,labelAt,observe,read_render,leakage]

private theorem equivalent_iff_measure {n m : Nat} (v w : Fin n → Journal m) :
    Equivalent v w ↔ measure v = measure w := by
  constructor
  · rintro ⟨roots,fee,⟨π,matchNames⟩,order⟩
    apply Leakage.ext
    · exact funext fun i => funext (roots i)
    · exact funext fee
    · funext x y
      simp only [measure,decide_eq_decide]
      rw [← matchNames x, ← matchNames y,π.injective.eq_iff]
    · funext x y
      simpa only [measure,decide_eq_decide] using order x y
  · intro eq
    have same (x y : Slot n m) : labelAt v x = labelAt v y ↔ labelAt w x = labelAt w y := by
      simpa [measure] using congrArg (fun l => Leakage.sameOrigin l x y) eq
    obtain ⟨π,acts⟩ := finite_renaming _ _ same (allSlots n m)
    refine ⟨fun i j => congrArg (fun l => Leakage.anchors l i j) eq,
      fun i => congrArg (fun l => Leakage.feeAnchor l i) eq,
      ⟨π,fun s => acts s (mem_allSlots s)⟩,?_⟩
    intro x y
    simpa [measure] using congrArg (fun l => Leakage.earlier l x y) eq

theorem equivalent_iff_same_leakage {n m : Nat} (h g : History n m) (a b : Input ↪ Nat) :
    Equivalent (observe a h) (observe b g) ↔ leakage h a = leakage g b := by
  rw [equivalent_iff_measure,measure_observe,measure_observe]

private theorem simulated_label {n m : Nat} (h : History n m) (a : Input ↪ Nat)
    (coins : Nat ↪o Nat) (s : Slot n m) :
    labelAt (simulate (leakage h a) coins) s = coins (rank (leakage h a) s) := by
  obtain ⟨i,c⟩ := s
  cases c <;> first | rfl | skip
  all_goals
    cases f : (h i).fallback with
    | some pair => simp [labelAt,read,simulate,leakage,f]
    | none =>
      have absent : (leakage h a).feeAnchor i = none := by simp [leakage,f]
      simp only [labelAt,read,simulate,absent,Option.map_none,Option.getD_none]
      apply congrArg coins
      apply (rank_eq_iff h a _ _).mpr
      simp [labelAt,read,observe,render,f]

/-- Sample fresh ordered labels for the disclosed classes. The coupled
permutation is global across proofs and all projected opaque field types. -/
theorem simulation {n m : Nat} (h : History n m) (a : Input ↪ Nat) (coins : Nat ↪o Nat) :
    Equivalent (observe a h) (simulate (leakage h a) coins) := by
  rw [equivalent_iff_measure]
  apply Leakage.ext
  · rfl
  · funext i
    cases f : (h i).fallback <;> simp [measure,observe,render,simulate,leakage,f]
  · funext x y
    simp only [measure,simulated_label,coins.injective.eq_iff,rank_eq_iff]
  · funext x y
    simp only [measure,simulated_label,OrderEmbedding.lt_iff_lt,rank_lt_iff]

end LEE.SettlementPrivacy.Batch
