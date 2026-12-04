import SpendBinding
import SettlementOutcome
import Mathlib.Data.List.Basic

/-! The apply boundary of tag 347821138182b9daf09b5a8472ef003d959f51b2,
`lee/state_machine/src/state/mod.rs:69–89,265–326,519–570`. Natural numbers
name addresses, roots, nullifiers, event payloads, keys and recovery notes.
Counts are in range. The root function is a parameter. The ordered commitment
projection reuses the symbolic commitment/publication openings from SpendBinding. -/
set_option autoImplicit false
namespace LEE.V041.SettlementAtomicity
open SpendBinding (Commitment Body)

structure PublicAccount where
  data : Nat := 0
  nonce : Nat := 0
  key : Nat := 0
  deriving DecidableEq, Inhabited

structure Publication where
  body : Body
  randomness : Option Nat := none
  deriving DecidableEq

def Publication.commitment (p : Publication) := SpendBinding.publication p.body p.randomness

abbrev Table (α : Type) := Nat → Option α
abbrev Binding := Nat × Nat
abbrev Spend := Nat × Nat

structure Ledger where
  accounts : Table PublicAccount := fun _ => none
  leaves : List Commitment := []
  /-- Only non-publication commitments enter the tag's commitment lookup index. -/
  registered : List Commitment := []
  roots : List Nat := []
  spent : List Nat := []
  publications : List (Nat × Publication) := []
  bindings : Table Nat := fun _ => none

structure Diff where
  signers : List (Nat × Nat) := []
  /-- First entry wins. Staging prepends the most recent write. -/
  writes : List (Nat × PublicAccount) := []
  notes : List Commitment := []
  spends : List Spend := []
  events : List Nat := []
  published : List Publication := []
  bindings : List Binding := []

inductive Fault where
  | chargeable (detail : Nat)
  | structural (detail : Nat)
  | boundaryMismatch (index : Nat)
  | crossMessageMismatch (index : Nat)
  | incompleteBoundary
  | unbound (address : Nat)
  | unboundAtApply (address : Nat)
  | creditOverflow
  | staleCommitment
  | spentNullifier (value : Nat)
  | unknownRoot (value : Nat)
  | duplicateNullifiers
  | usedBinding (address : Nat)
  deriving DecidableEq

def Fault.charged : Fault → Bool
  | .chargeable _ | .unbound _ | .creditOverflow | .boundaryMismatch _
  | .crossMessageMismatch _ | .incompleteBoundary => true
  | _ => false

def unboundAddress (base : Ledger) (bs : List Binding) (ps : List Publication) : Option Nat := do
  let p ← ps.find? fun p => p.randomness.isNone && (bs.lookup p.body.to.1).isNone &&
    (base.bindings p.body.to.1).isNone
  return p.body.to.1

/-- Selection classifies an unbound asynchronous destination as chargeable.
An unbound clear publication at application is invalid input at that head. -/
def unsupported (base : Ledger) (bs : List Binding) (ps : List Publication) : Option Fault :=
  (unboundAddress base bs ps).map Fault.unbound

private def spendFault (s : Ledger) : List Spend → Option Fault
  | [] => none
  | (n,r)::rest => if n ∈ s.spent then some (.spentNullifier n)
    else if r ∉ s.roots then some (.unknownRoot r) else spendFault s rest

private def bindingFault (s : Ledger) (seen : List Nat) : List Binding → Option Fault
  | [] => none
  | (a,_)::rest => if a ∈ seen || (s.bindings a).isSome then some (.usedBinding a)
    else bindingFault s (a::seen) rest

def preflight (s : Ledger) (d : Diff) : Option Fault :=
  (spendFault s d.spends).orElse fun _ =>
    if !(d.spends.map Prod.fst).Nodup then some .duplicateNullifiers
    else (bindingFault s [] d.bindings).orElse fun _ =>
      (unboundAddress s d.bindings d.published).map Fault.unboundAtApply

private theorem spendFault_none {s rows} (ok : spendFault s rows = none) :
    ∀ p ∈ rows, p.1 ∉ s.spent ∧ p.2 ∈ s.roots := by
  induction rows with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨n,r⟩ := head
    simp only [spendFault] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    intro p hp
    rcases List.mem_cons.mp hp with rfl | tail
    · exact ⟨by assumption,by simpa using ‹¬ r ∉ s.roots›⟩
    · exact ih ok p tail

theorem preflight_spends {s d} (accepted : preflight s d = none) :
    (d.spends.map Prod.fst).Nodup ∧ ∀ p ∈ d.spends, p.1 ∉ s.spent ∧ p.2 ∈ s.roots := by
  cases spend : spendFault s d.spends with
  | some e => simp [preflight,spend] at accepted
  | none =>
    refine ⟨?_,spendFault_none spend⟩
    by_contra dup
    simp [preflight,spend,dup] at accepted

def logSuffix (d : Diff) := d.notes ++ d.published.map Publication.commitment

private def put {α : Type} (t : Table α) (k : Nat) (v : α) : Table α :=
  fun a => if a = k then some v else t a

private def applyWrites {α : Type} (t : Table α) (xs : List (Nat × α)) : Table α :=
  xs.foldr (fun (a,v) m => put m a v) t

private def rotate (old : Option PublicAccount) (key : Nat) : Option PublicAccount :=
  let a := old.getD {}
  some {a with nonce := a.nonce+1, key := key}

private def applySigners (t : Table PublicAccount) (signers : List (Nat × Nat)) :=
  signers.foldl (fun m (a,key) => fun x => if x=a then rotate (m a) key else m x) t

private def positions (start : Nat) (xs : List Publication) :=
  (xs.zipIdx start).map fun (p,i) => (i,p)

private def appendMessages : Nat → List Publication → List (Nat × Publication)
  | _, [] => []
  | n, p::ps => (n,p)::appendMessages (n+1) ps

private def writeDiff (rootOf : List Commitment → Nat) (s : Ledger) (d : Diff) : Ledger :=
    let base := s.leaves ++ d.notes
    let leaves := base ++ d.published.map Publication.commitment
    let root := rootOf leaves
    ⟨applySigners (applyWrites s.accounts d.writes) d.signers, leaves,
      d.notes ++ s.registered, s.roots.insert root, d.spends.map Prod.fst ++ s.spent,
      s.publications ++ appendMessages base.length d.published,
      applyWrites s.bindings d.bindings⟩

def applyDiff (rootOf : List Commitment → Nat) (s : Ledger) (d : Diff) :
    Except Fault (Ledger × List Nat) :=
  match preflight s d with
  | some e => .error e
  | none => .ok (writeDiff rootOf s d, d.events)

/-- Pointwise specification. Read the latest staged account or the live one,
then advance that address's signers in order. A publication is indexed immediately
after all existing leaves and the selected note commitments. -/
def specifiedAccount (s : Ledger) (d : Diff) (a : Nat) :=
  let initial := (d.writes.lookup a).orElse fun _ => s.accounts a
  d.signers.foldl (fun value (signer,key) => if a = signer then rotate value key else value) initial

structure Applied (rootOf : List Commitment → Nat) (s : Ledger) (d : Diff)
    (final : Ledger) (receipt : List Nat) : Prop where
  checked : preflight s d = none
  accounts : ∀ a, final.accounts a = specifiedAccount s d a
  leaves : final.leaves = s.leaves ++ logSuffix d
  registered : final.registered = d.notes ++ s.registered
  roots : final.roots = s.roots.insert (rootOf (s.leaves ++ logSuffix d))
  spent : final.spent = d.spends.map Prod.fst ++ s.spent
  publications : final.publications = s.publications ++ positions (s.leaves.length + d.notes.length) d.published
  bindings : ∀ a, final.bindings a = (d.bindings.lookup a).orElse fun _ => s.bindings a
  events : receipt = d.events

private theorem reads {α : Type} (t : Table α) (xs : List (Nat × α)) (a : Nat) :
    applyWrites t xs a = (xs.lookup a).orElse fun _ => t a := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨n,v⟩ := head
    by_cases eq : a = n
    · simp [applyWrites,put,List.lookup,eq]
    · have different : (a == n) = false := beq_eq_false_iff_ne.mpr eq
      simpa [applyWrites,put,List.lookup,eq,different] using ih

private theorem rotates (t : Table PublicAccount) (xs : List (Nat × Nat)) (a : Nat) :
    applySigners t xs a =
    xs.foldl (fun value (signer,key) => if a = signer then rotate value key else value) (t a) := by
  induction xs generalizing t with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨n,key⟩ := head
    simp only [applySigners,List.foldl_cons] at *
    rw [ih]
    by_cases eq : a = n <;> simp [eq]

private theorem indexes (ps : List Publication) (n : Nat) : appendMessages n ps = positions n ps := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih => simp [appendMessages,positions,List.zipIdx_cons,ih,positions]

private theorem Applied.unique {r s d f g xs ys} (a : Applied r s d f xs) (b : Applied r s d g ys) :
    (f,xs) = (g,ys) := by
  have acc := funext fun n => (a.accounts n).trans (b.accounts n).symm
  have bind := funext fun n => (a.bindings n).trans (b.bindings n).symm
  cases f; cases g
  simp only [Prod.mk.injEq, Ledger.mk.injEq]
  exact ⟨⟨acc,a.leaves.trans b.leaves.symm,a.registered.trans b.registered.symm,
    a.roots.trans b.roots.symm,a.spent.trans b.spent.symm,
    a.publications.trans b.publications.symm,bind⟩,a.events.trans b.events.symm⟩

theorem apply_ok_iff {r s d f xs} :
    applyDiff r s d = .ok (f,xs) ↔ Applied r s d f xs := by
  cases check : preflight s d with
  | some e => simp [applyDiff,check]; exact fun a => by simpa [check] using a.checked
  | none =>
    simp only [applyDiff,check,Except.ok.injEq]
    have spec : Applied r s d (writeDiff r s d) d.events :=
      ⟨check, fun a => (rotates _ _ a).trans (by simp [specifiedAccount,reads]),
       by simp [writeDiff,logSuffix], rfl, by simp [writeDiff,logSuffix], rfl,
       by simp [writeDiff,indexes], fun a => reads _ _ a, rfl⟩
    constructor
    · intro eq; cases eq; exact spec
    · exact spec.unique

theorem apply_error_iff {r s d e} : applyDiff r s d = .error e ↔ preflight s d = some e := by
  cases check : preflight s d <;> simp [applyDiff,check]

end LEE.V041.SettlementAtomicity
