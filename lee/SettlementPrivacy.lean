import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Pairing

/-! # A nominal chain observer for private presentations

Each proof in the finite history has one real private account action and one
blinded recovery binding. This projects the tagged `PrivateAction`,
`RecoveryBinding`, and `FeeFallback` to nullifiers, roots, addresses, and
encapsulations. Action sorting is inert with one action. There are no filler
rows. Ciphertext bytes and lengths, commitments, boundary deliveries, fees in
cleartext, and the other journal and transaction fields are outside this
projection. The source at tag `v0.4.1` is
`lee/state_machine/core/src/circuit_io.rs` (FeeFallback and PrivateAction),
`lee/state_machine/core/src/recovery.rs` (address and recovery note), and
`lee/privacy_preserving_circuit/src/output.rs` (account transition, optional
fallback, recovery-key match, and independent commitment sorting).
Eligibility says the matching fee credit crossed and the payer
covers it, in the slice with decodable native balances and no other payer.

Opaque names have equality as their sole operation. Distinct nominal inputs
from the three primitive domains have distinct names. Roots stay literal in a
separate public sort. The theorem is for fresh opaque names outside any prior
public dictionary, for observers without opening, viewing or spending keys.
Prior journals can be included in the history. No external dictionary of
opaque labels is supplied. The projection precedes settlement branch selection.
-/
set_option autoImplicit false
namespace LEE.SettlementPrivacy

/-- Symbolic regular account identity. Sharing a viewing key alone does not
make two canonical accounts identical. -/
structure Account where
  spendKey : Nat
  viewingKey : Nat
  deriving DecidableEq

structure Note where
  owner : Account
  predecessor : Nat
  ephemeral : Nat

structure Presentation where
  receiver : Account
  opening : Nat
  ephemeral : Nat

structure Fee where
  amount : Nat
  creditCrossed : Bool

structure Record where
  main : Note
  recovery : Presentation
  root : Nat
  preBalance : Nat
  fee : Option Fee

def offersFallback (r : Record) : Bool :=
  r.fee.any fun f => f.creditCrossed && decide (f.amount ≤ r.preBalance)

abbrev History (n : Nat) := Fin n → Record

/-- False selects the main note, true the recovery binding. These are exactly
the two arguments determining the tagged deterministic encapsulation. -/
private def kemKey (r : Record) (recovery : Bool) : Nat × Nat :=
  if recovery then (r.recovery.receiver.viewingKey,r.recovery.ephemeral)
  else (r.main.owner.viewingKey,r.main.ephemeral)

private def spendKey (r : Record) := (r.main.owner,r.main.predecessor)
private def aliasKey (r : Record) := (r.recovery.receiver,r.recovery.opening)

inductive Secret where
  | nullifier (account : Account) (predecessor : Nat)
  | blinded (account : Account) (opening : Nat)
  | encapsulation (viewingKey ephemeral : Nat)
  deriving DecidableEq

/-- A projected action and recovery binding. The fallback stores only its
nullifier and anchor here. The tagged serialized fallback has no epk field. -/
structure Row (Name : Type) where
  root : Nat
  mainNullifier : Name
  mainEpk : Name
  address : Name
  recoveryEpk : Name
  fallback : Option (Name × Nat)
  deriving DecidableEq

/-- The actual symbolic renderer hashes the spend and blinded account inputs
and encapsulates from the recipient key and ephemeral secret. The tagged
recovery optimization explicitly reuses the action epk when both match.
Fee-only material copies the already emitted payer nullifier and root. -/
def render (name : Secret ↪ Nat) (r : Record) : Row Nat :=
  let nf := name (.nullifier r.main.owner r.main.predecessor)
  let epk := name (.encapsulation r.main.owner.viewingKey r.main.ephemeral)
  let recover := if kemKey r true = kemKey r false then epk
    else name (.encapsulation r.recovery.receiver.viewingKey r.recovery.ephemeral)
  ⟨r.root,nf,epk,name (.blinded r.recovery.receiver r.recovery.opening),recover,
   if offersFallback r then some (nf,r.root) else none⟩

def observe {n : Nat} (name : Secret ↪ Nat) (h : History n) := fun i => render name (h i)

/-- Allowed information is specified on semantic inputs. The relation on KEM
uses spans both notes and recoveries across the entire history. No secret key,
opaque field value, or account identity appears in the leakage. -/
@[ext] structure Leakage (n : Nat) where
  roots : Fin n → Nat
  fallbackAvailable : Fin n → Bool
  sameSpend : Fin n → Fin n → Bool
  sameOpening : Fin n → Fin n → Bool
  sameEncapsulation : Fin n × Bool → Fin n × Bool → Bool

def leakage {n : Nat} (h : History n) : Leakage n :=
  ⟨fun i => (h i).root, fun i => offersFallback (h i),
   fun i j => decide (spendKey (h i) = spendKey (h j)),
   fun i j => decide (aliasKey (h i) = aliasKey (h j)),
   fun i j => decide (kemKey (h i.1) i.2 = kemKey (h j.1) j.2)⟩

inductive Slot (n : Nat) where
  | spend (i : Fin n)
  | address (i : Fin n)
  | kem (i : Fin n) (recovery : Bool)
  deriving DecidableEq

private def slots (n : Nat) : List (Slot n) :=
  List.ofFn Slot.spend ++ List.ofFn Slot.address ++ List.ofFn (Slot.kem · false) ++ List.ofFn (Slot.kem · true)

private theorem mem_slots {n : Nat} (a : Slot n) : a ∈ slots n := by
  cases a with
  | spend i => simp [slots]
  | address i => simp [slots]
  | kem i mode => cases mode <;> simp [slots]

private def keyAt {n : Nat} (h : History n) : Slot n → Secret
  | .spend i => .nullifier (h i).main.owner (h i).main.predecessor
  | .address i => .blinded (h i).recovery.receiver (h i).recovery.opening
  | .kem i r => .encapsulation (kemKey (h i) r).1 (kemKey (h i) r).2

private def related {n : Nat} (l : Leakage n) : Slot n → Slot n → Bool
  | .spend i, .spend j => l.sameSpend i j
  | .address i, .address j => l.sameOpening i j
  | .kem i a, .kem j b => l.sameEncapsulation (i,a) (j,b)
  | _, _ => false

private theorem related_iff {n : Nat} (h : History n) (a b : Slot n) :
    related (leakage h) a b = true ↔ keyAt h a = keyAt h b := by
  cases a <;> cases b <;> simp [related,leakage,keyAt,spendKey,aliasKey,Prod.ext_iff]

/-- Choose one fresh coin for each observed equivalence class. Choosing its
least assigned coin depends only on the allowed relation and proposed coins. -/
private noncomputable def least (p : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ k, p k then Nat.find h else 0

private theorem least_spec {p : Nat → Prop} (h : ∃ k, p k) : p (least p) := by
  classical
  simpa [least,h] using Nat.find_spec h

private def available {n : Nat} (l : Leakage n) (coins : Slot n ↪ Nat) (a : Slot n) (k : Nat) : Prop :=
  ∃ b, related l b a = true ∧ coins b = k

private noncomputable def fresh {n : Nat} (l : Leakage n) (coins : Slot n ↪ Nat) (a : Slot n) :=
  least (available l coins a)

private theorem fresh_eq_iff {n : Nat} (h : History n) (coins : Slot n ↪ Nat) (a b : Slot n) :
    fresh (leakage h) coins a = fresh (leakage h) coins b ↔ keyAt h a = keyAt h b := by
  have existsCoin (i : Slot n) : ∃ k, available (leakage h) coins i k :=
    ⟨_,i,(related_iff h i i).mpr rfl,rfl⟩
  constructor
  · intro eq
    obtain ⟨x,rx,cx⟩ := least_spec (existsCoin a)
    obtain ⟨y,ry,cy⟩ := least_spec (existsCoin b)
    have same : x = y := coins.injective (cx.trans (eq.trans cy.symm))
    cases same
    exact ((related_iff h _ _).mp rx).symm.trans ((related_iff h _ _).mp ry)
  · intro equal
    apply congrArg least
    funext k
    apply propext
    simp only [available, related_iff, equal]

noncomputable def simulate {n : Nat} (l : Leakage n) (coins : Slot n ↪ Nat) (i : Fin n) : Row Nat :=
  let label := fresh l coins
  ⟨l.roots i,label (.spend i),label (.kem i false),label (.address i),label (.kem i true),
   if l.fallbackAvailable i then some (label (.spend i),l.roots i) else none⟩

def rename (π : Equiv.Perm Nat) (r : Row Nat) : Row Nat :=
  ⟨r.root,π r.mainNullifier,π r.mainEpk,π r.address,π r.recoveryEpk,
   r.fallback.map fun (label,root) => (π label,root)⟩

/-- Extend an equality-preserving correspondence on finitely many observed
names to a permutation of the whole opaque name space. -/
theorem finite_renaming {I : Type} (x y : I → Nat)
    (same : ∀ a b, x a = x b ↔ y a = y b) (slots : List I) :
    ∃ π : Equiv.Perm Nat, ∀ a ∈ slots, π (x a) = y a := by
  induction slots with
  | nil => exact ⟨Equiv.refl _,by simp⟩
  | cons a tail ih =>
    obtain ⟨old,acts⟩ := ih
    refine ⟨old.trans (Equiv.swap (old (x a)) (y a)),?_⟩
    intro b membership
    rcases List.mem_cons.mp membership with rfl | oldSlot
    · simp
    · by_cases equal : x b = x a
      · rw [equal,(same b a).mp equal]; simp
      · have diff : old (x b) ≠ old (x a) := fun eq => equal (old.injective eq)
        have away : old (x b) ≠ y a := by simpa [acts b oldSlot,← same] using equal
        simpa [Equiv.swap_apply_of_ne_of_ne diff away] using acts b oldSlot

private theorem recovery_epk (name : Secret ↪ Nat) (r : Record) :
    (render name r).recoveryEpk = name (.encapsulation (kemKey r true).1 (kemKey r true).2) := by
  change (if kemKey r true = kemKey r false then name _ else name _) = _
  by_cases share : kemKey r true = kemKey r false
  · rw [if_pos share]
    exact congrArg (fun pair : Nat × Nat => name (.encapsulation pair.1 pair.2)) share.symm
  · rw [if_neg share]; rfl

/-- A simulator with fresh coins reproduces the entire projected history up
to one consistent permutation. No equality of the rendered histories is a premise. -/
theorem simulation {n : Nat} (h : History n) (name : Secret ↪ Nat) (coins : Slot n ↪ Nat) :
    ∃ π : Equiv.Perm Nat, ∀ i, rename π (observe name h i) = simulate (leakage h) coins i := by
  classical
  obtain ⟨π,acts⟩ := finite_renaming (fun a => name (keyAt h a)) (fresh (leakage h) coins)
    (fun a b => by rw [name.injective.eq_iff, fresh_eq_iff]) (slots n)
  have atSlot (a : Slot n) := acts a (mem_slots a)
  refine ⟨π,fun i => ?_⟩
  unfold observe rename
  rw [recovery_epk]
  unfold simulate
  simp only [← atSlot]
  cases fee : offersFallback (h i) <;> simp [render,leakage,fee,keyAt,kemKey]


/-- Nominal equality of histories uses one permutation for every field in
every proof. Independent renamings per proof would erase inter-proof linkage. -/
def Equivalent {n : Nat} (x y : Fin n → Row Nat) : Prop :=
  ∃ π : Equiv.Perm Nat, ∀ i, rename π (x i) = y i

private theorem rename_trans (a b : Equiv.Perm Nat) (r : Row Nat) :
    rename (a.trans b) r = rename b (rename a r) := by
  obtain ⟨root,n,e,addr,k,f⟩ := r
  cases f <;> rfl

private theorem rename_back (a : Equiv.Perm Nat) (r : Row Nat) : rename a.symm (rename a r) = r := by
  obtain ⟨root,n,e,addr,k,f⟩ := r
  cases f with
  | none => simp [rename]
  | some pair => obtain ⟨_,_⟩ := pair; simp [rename]

/-- Two histories with the allowed leakage in common admit the same simulated
observation. This is a coupling in the symbolic equality-only model. -/
theorem unlinkable_of_same_leakage {n : Nat} (h g : History n) (left right : Secret ↪ Nat)
    (same : leakage h = leakage g) : Equivalent (observe left h) (observe right g) := by
  let coins : Slot n ↪ Nat := ⟨(slots n).idxOf, fun {x y} =>
    (List.idxOf_inj (mem_slots x) (mem_slots y)).mp⟩
  obtain ⟨π,p⟩ := simulation h left coins
  obtain ⟨τ,q⟩ := simulation g right coins
  refine ⟨π.trans τ.symm,fun i => ?_⟩
  rw [rename_trans, p, same, ← q, rename_back]

/-- An observer can test note/recovery encapsulation equality without a key.
The computation responds to both coordinates of the deterministic KEM input. -/
theorem linked_iff (name : Secret ↪ Nat) (r : Record) :
    (render name r).recoveryEpk = (render name r).mainEpk ↔
    r.recovery.receiver.viewingKey = r.main.owner.viewingKey ∧ r.recovery.ephemeral = r.main.ephemeral := by
  rw [recovery_epk]
  change name (.encapsulation _ _) = name (.encapsulation _ _) ↔ _
  rw [name.injective.eq_iff]
  simp [kemKey]

/-- The two serialized fallback fields equal the main spend and the literal
root whenever the fallback exists. A second fallback epk is unnecessary. -/
theorem fallback_link (name : Secret ↪ Nat) (r : Record) (fee : offersFallback r = true) :
    (render name r).fallback = some ((render name r).mainNullifier,(render name r).root) := by
  simp [render,fee]

private theorem linked_invariant {n : Nat} {x y : Fin n → Row Nat} (eq : Equivalent x y) (i : Fin n) :
    (x i).recoveryEpk = (x i).mainEpk ↔ (y i).recoveryEpk = (y i).mainEpk := by
  obtain ⟨π,acts⟩ := eq
  rw [← acts i]
  exact π.injective.eq_iff.symm

/-- Measure the public equalities after rendering. This observer calculation
can be compared against the independently defined semantic leakage. -/
def measure {n : Nat} (rows : Fin n → Row Nat) : Leakage n :=
  let kem := fun (s : Fin n × Bool) => if s.2 then (rows s.1).recoveryEpk else (rows s.1).mainEpk
  ⟨fun i => (rows i).root, fun i => (rows i).fallback.isSome,
   fun i j => decide ((rows i).mainNullifier = (rows j).mainNullifier),
   fun i j => decide ((rows i).address = (rows j).address),
   fun i j => decide (kem i = kem j)⟩

private theorem epk_at (name : Secret ↪ Nat) (r : Record) (which : Bool) :
    (if which then (render name r).recoveryEpk else (render name r).mainEpk) =
      name (.encapsulation (kemKey r which).1 (kemKey r which).2) := by
  cases which with
  | false => rfl
  | true => exact recovery_epk name r

/-- The projected fields reveal each allowed equality, the public roots, and
the presence of each fallback. -/
theorem measure_observe {n : Nat} (h : History n) (name : Secret ↪ Nat) :
    measure (observe name h) = leakage h := by
  apply Leakage.ext
  · rfl
  · funext i
    cases fee : offersFallback (h i) <;> simp [measure, observe, render, leakage, fee]
  · funext i j
    simp [measure,observe,render,leakage,spendKey,name.injective.eq_iff]
  · funext i j
    simp [measure,observe,render,leakage,aliasKey,name.injective.eq_iff]
  · funext i j
    simp only [measure,observe,epk_at,leakage,name.injective.eq_iff,Secret.encapsulation.injEq,Prod.ext_iff]

private theorem measure_rename {n : Nat} (π : Equiv.Perm Nat) (rows : Fin n → Row Nat) :
    measure (fun i => rename π (rows i)) = measure rows := by
  apply Leakage.ext
  · rfl
  · funext i
    simp [measure,rename]
  · funext i j
    simp [measure,rename]
  · funext i j
    simp [measure,rename]
  · funext i j
    obtain ⟨i,a⟩ := i
    obtain ⟨j,b⟩ := j
    cases a <;> cases b <;> simp [measure,rename]

theorem equivalent_iff_same_leakage {n : Nat} (h g : History n) (left right : Secret ↪ Nat) :
    Equivalent (observe left h) (observe right g) ↔ leakage h = leakage g := by
  constructor
  · rintro ⟨π,renameEq⟩
    rw [← measure_observe h left, ← measure_observe g right, ← measure_rename π, funext renameEq]
  · exact unlinkable_of_same_leakage _ _ _ _

namespace Examples

/-- A simultaneous injection of all primitive inputs exists. The coding is a
witness of consistency for the free-name abstraction. It is hidden from the
nominal observer. -/
theorem names_exist : Nonempty (Secret ↪ Nat) := by
  let code : Secret → Nat
    | .nullifier a p => Nat.pair 0 (Nat.pair a.spendKey (Nat.pair a.viewingKey p))
    | .blinded a o => Nat.pair 1 (Nat.pair a.spendKey (Nat.pair a.viewingKey o))
    | .encapsulation v e => Nat.pair 2 (Nat.pair v e)
  refine ⟨⟨code,?_⟩⟩
  intro x y equal
  cases x <;> cases y <;> simp [code,Nat.pair_eq_pair] at equal
  all_goals (try cases_type Account); simp_all

/-- The first record presents the main account. The second either presents
that same account again or a different receiver. Both use distinct openings.
The flag requests reuse of the main KEM input in the first proof. -/
private def history (secondReceiver : Nat) (reuse : Bool) : History 2 := fun i =>
  let receiver := if i.val = 0 then 7 else secondReceiver
  let mainEsk := 2 * i.val
  ⟨⟨⟨7,7⟩,i.val,mainEsk⟩,
   ⟨⟨receiver,receiver⟩,i.val,if reuse && i.val == 0 then mainEsk else mainEsk + 1⟩,
   23,10,some ⟨2,true⟩⟩

private theorem fresh_leakage : leakage (history 7 false) = leakage (history 9 false) := by
  unfold leakage
  congr 1
  · funext i j
    have split (k : Fin 2) : k = 0 ∨ k = 1 := by omega
    rcases split i with rfl | rfl <;> rcases split j with rfl | rfl <;> decide
  · funext i j
    obtain ⟨i,a⟩ := i
    obtain ⟨j,b⟩ := j
    have split (k : Fin 2) : k = 0 ∨ k = 1 := by omega
    rcases split i with rfl | rfl <;> rcases split j with rfl | rfl <;> cases a <;> cases b <;> decide

/-- Two fresh blinded presentations of the same account can be coupled with
presentations of two different accounts, including the payer fallback links. -/
theorem same_receiver_or_two (left right : Secret ↪ Nat) :
    ((history 7 false 0).recovery.receiver = (history 7 false 1).recovery.receiver) ∧
    ((history 9 false 0).recovery.receiver ≠ (history 9 false 1).recovery.receiver) ∧
    Equivalent (observe left (history 7 false)) (observe right (history 9 false)) :=
  ⟨rfl,by decide,unlinkable_of_same_leakage _ _ _ _ fresh_leakage⟩

/-- Keeping accounts, openings, roots, and fees fixed but reusing the note's
ephemeral input in one recovery gives the observer a decisive equality test. -/
theorem reuse_distinguishes (left right : Secret ↪ Nat) :
    ¬ Equivalent (observe left (history 7 true)) (observe right (history 7 false)) := by
  intro eq
  have present := (linked_iff left (history 7 true 0)).mpr (by decide)
  have missing := (linked_iff right (history 7 false 0)).mp ((linked_invariant eq 0).mp present)
  exact (by decide : ¬ (history 7 false 0).recovery.ephemeral = (history 7 false 0).main.ephemeral) missing.2

end Examples
end LEE.SettlementPrivacy
