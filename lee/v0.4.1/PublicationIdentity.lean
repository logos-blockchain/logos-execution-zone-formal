import SettlementSpend

/-! # Identity of a durable publication on one release history

At tag `347821138182b9daf09b5a8472ef003d959f51b2`, state/mod.rs:67–91,
317–323,391–424,454–456 appends note leaves before message leaves and indexes
publications by their assigned tree positions. A clear entry contains its
body. For a sealed entry the catalog stores ciphertext and a commitment. The
symbolic model's body and randomness are ghost opening data, not fields of
the publicly readable entry. The claim computes its commitment, checks its
position/path, selects the recipient's canonical or blinded witness, and
derives the nullifier from that key, commitment and position
(core/src/circuit_io.rs:251–280). The key function assumes the recipient
consistency condition studied in SpendBinding. -/
set_option autoImplicit false
namespace LEE.V041.PublicationIdentity
open SpendBinding (Commitment Body Digest Hashing Action BranchCollision)
open SettlementAtomicity (Ledger Diff Publication Applied)

def opening : Commitment → Option Publication
  | .clear b => some ⟨b,none⟩
  | .sealed_ b rho => some ⟨b,some rho⟩
  | _ => none

@[simp] theorem opening_commitment (p : Publication) : opening p.commitment = some p := by
  obtain ⟨b,rho⟩ := p
  cases rho <;> rfl

def catalog (base : Nat) : List Commitment → List (Nat × Publication)
  | [] => []
  | c::cs => match opening c with
    | none => catalog (base+1) cs
    | some p => (base,p)::catalog (base+1) cs

def CatalogOK (s : Ledger) := s.publications = catalog 0 s.leaves

/-- The apply model admits arbitrary note strings. To recover a publication
from a leaf alone, note commitments must inhabit the non-message domains.
This condition concerns the ghost commitment constructors. -/
def NotesSeparate (d : Diff) := ∀ c ∈ d.notes, opening c = none

theorem empty_catalog : CatalogOK ({} : Ledger) := rfl

private theorem catalog_append (a b : List Commitment) (n : Nat) :
    catalog n (a ++ b) = catalog n a ++ catalog (n+a.length) b := by
  induction a generalizing n with
  | nil => simp [catalog]
  | cons c cs ih =>
    cases eq : opening c <;> simp [catalog,eq,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem catalog_notes {xs : List Commitment} (sep : ∀ c ∈ xs, opening c = none) (n : Nat) :
    catalog n xs = [] := by
  induction xs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    simp [catalog,sep c (by simp),ih (fun c hc => sep c (by simp [hc]))]

private theorem catalog_publications (ps : List Publication) (n : Nat) :
    catalog n (ps.map Publication.commitment) = (ps.zipIdx n).map fun (p,k) => (k,p) := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih => simp [catalog,List.zipIdx_cons,ih]

theorem catalog_after_apply {r s d f events} (prior : CatalogOK s)
    (applied : Applied r s d f events) (sep : NotesSeparate d) : CatalogOK f := by
  unfold CatalogOK at *
  rw [applied.publications,applied.leaves,SettlementAtomicity.logSuffix,catalog_append,
    catalog_append,catalog_notes sep,catalog_publications,prior]
  simp
  rfl

private theorem index_entry (ps : List Publication) (n j : Nat) :
    ((ps.zipIdx n).map (fun (p,k) => (k,p)))[j]? = ps[j]?.map (fun p => (n+j,p)) := by
  induction ps generalizing n j with
  | nil => rfl
  | cons p ps ih =>
    cases j with
    | zero => rfl
    | succ j => simpa [List.zipIdx_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n+1) j

/-- No validity premise on the old catalog is needed to locate the new entry
in the appended suffix. Prefix validity is needed for lookup uniqueness. -/
theorem applied_publication {r s d f events j p} (applied : Applied r s d f events)
    (atIndex : d.published[j]? = some p) :
    let pos := s.leaves.length + d.notes.length + j
    f.publications[s.publications.length + j]? = some (pos,p) ∧
    f.leaves[pos]? = some p.commitment := by
  dsimp only
  constructor
  · rw [applied.publications,List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    exact (index_entry d.published _ _).trans (by rw [atIndex]; rfl)
  · rw [applied.leaves,SettlementAtomicity.logSuffix,← List.append_assoc,
      List.getElem?_append_right (by simp)]
    simp [atIndex]

private theorem before {n k : Nat} (lt : k < n) (cs : List Commitment) :
    (catalog n cs).lookup k = none := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    have ne : (k == n) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt)
    cases eq : opening c <;> simp [catalog,eq,List.lookup,ne,ih (by omega : k < n+1)]

private theorem lookup_catalog (cs : List Commitment) (base j : Nat) :
    (catalog base cs).lookup (base+j) = cs[j]?.bind opening := by
  induction cs generalizing base j with
  | nil => rfl
  | cons c cs ih =>
    cases j with
    | zero =>
      cases eq : opening c <;> simp [catalog,eq,List.lookup,before (by omega : base < base+1)]
    | succ j =>
      have ne : (base+(j+1) == base) = false := beq_eq_false_iff_ne.mpr (by omega)
      have pos : base+(j+1) = base+1+j := by omega
      have away : (base+1+j == base) = false := pos ▸ ne
      cases eq : opening c <;> simp [catalog,eq,List.lookup,ne,away,pos,ih]

theorem catalog_lookup {s : Ledger} (valid : CatalogOK s) (k : Nat) :
    s.publications.lookup k = s.leaves[k]?.bind opening := by
  rw [valid]
  simpa using lookup_catalog s.leaves 0 k

private theorem catalog_member {base cs k p} (mem : (k,p) ∈ catalog base cs) :
    base ≤ k ∧ (catalog base cs).lookup k = some p := by
  induction cs generalizing base with
  | nil => contradiction
  | cons c cs ih =>
    cases eq : opening c with
    | none =>
      simp [catalog,eq] at mem ⊢
      obtain ⟨bound,hit⟩ := ih mem
      exact ⟨by omega,hit⟩
    | some a =>
      simp only [catalog,eq,List.mem_cons] at mem
      rcases mem with here | later
      · cases here; simp [catalog,eq,List.lookup]
      · obtain ⟨bound,hit⟩ := ih later
        have ne : (k == base) = false := beq_eq_false_iff_ne.mpr (by omega)
        exact ⟨by omega,by simpa [catalog,eq,List.lookup,ne] using hit⟩

theorem unique_catalog_entry {s : Ledger} (valid : CatalogOK s) {k p q}
    (left : (k,p) ∈ s.publications) (right : (k,q) ∈ s.publications) : p = q := by
  rw [valid] at left right
  exact Option.some.inj ((catalog_member left).2.symm.trans (catalog_member right).2)

private theorem catalog_sorted (n : Nat) (cs : List Commitment) :
    (catalog n cs).Pairwise (fun x y => x.1 < y.1) := by
  induction cs generalizing n with
  | nil => exact .nil
  | cons c cs ih =>
    cases eq : opening c with
    | none => simpa [catalog,eq] using ih (n+1)
    | some p =>
      simp only [catalog,eq,List.pairwise_cons]
      refine ⟨?_,ih _⟩
      rintro ⟨k,v⟩ mem
      exact (catalog_member mem).1

theorem catalog_distinct_keys {s : Ledger} (valid : CatalogOK s) : (s.publications.map Prod.fst).Nodup := by
  rw [valid]
  exact List.pairwise_map.mpr ((catalog_sorted 0 s.leaves).imp (fun h => Nat.ne_of_lt h))

/-- Inclusive lower-bound query used by the tagged publications iterator.
If the exact key is absent, this can start at a later assigned position. -/
def fromPosition (s : Ledger) (k : Nat) := s.publications.filter (fun x => decide (k ≤ x.1))

private theorem range_starts_at {xs : List (Nat × Publication)} {k p}
    (sorted : xs.Pairwise (fun x y => x.1 < y.1)) (hit : (k,p) ∈ xs) :
    (xs.filter (fun x => decide (k ≤ x.1))).head? = some (k,p) := by
  induction xs with
  | nil => contradiction
  | cons head rest ih =>
    rcases List.mem_cons.mp hit with rfl | later
    · simp
    · have greater := (List.pairwise_cons.mp sorted).1 (k,p) later
      simp [List.filter_cons, Nat.not_le_of_gt greater, ih (List.pairwise_cons.mp sorted).2 later]

theorem fromPosition_exact {s : Ledger} (valid : CatalogOK s) {k p}
    (hit : s.publications.lookup k = some p) : (fromPosition s k).head? = some (k,p) := by
  obtain ⟨before,after,entries,_⟩ := List.lookup_eq_some_iff.mp hit
  exact range_starts_at (valid ▸ catalog_sorted 0 s.leaves) (by rw [entries]; simp)

/-- Both the committed leaf list and the catalog retain their old entries
through a sequence of selected receipts, including rejected applications. -/
theorem trace_prefixes {D : Type} {h : Hashing D} {keys hash rootId rootOf s choices acts f}
    (run : SettlementSpend.Trace h keys hash rootId rootOf s choices acts f) :
    ∃ leaves entries, f.leaves = s.leaves ++ leaves ∧ f.publications = s.publications ++ entries := by
  induction run with
  | initial => exact ⟨[],[],by simp,by simp⟩
  | next _ batch ih =>
    obtain ⟨ls,ps,hl,hp⟩ := ih
    cases batch with
    | rejected | failed => exact ⟨ls,ps,hl,hp⟩
    | applied _ accepted _ =>
      have a := SettlementAtomicity.apply_ok_iff.mp accepted
      exact ⟨_,_,by rw [a.leaves,hl,List.append_assoc],by rw [a.publications,hp,List.append_assoc]⟩

theorem trace_catalog {D : Type} {h : Hashing D} {keys hash rootId rootOf s choices acts f}
    (run : SettlementSpend.Trace h keys hash rootId rootOf s choices acts f) (prior : CatalogOK s)
    (sep : ∀ choice ∈ choices, ∀ d, choice.value? = some d → NotesSeparate d) : CatalogOK f := by
  induction run with
  | initial => exact prior
  | @next choices past mid choice now final _ batch ih =>
    have old := ih (fun c hc => sep c (by simp [hc]))
    cases batch with
    | rejected | failed => exact old
    | applied sel applied _ =>
      exact catalog_after_apply old (SettlementAtomicity.apply_ok_iff.mp applied) (sep _ (by simp) _ sel)

theorem published_through_trace {D : Type} {h : Hashing D} {keys hash rootId rootOf}
    {r s d staged receipt j p choices acts final} (applied : Applied r s d staged receipt)
    (atIndex : d.published[j]? = some p)
    (later : SettlementSpend.Trace h keys hash rootId rootOf staged choices acts final) :
    let pos := s.leaves.length + d.notes.length + j
    final.publications[s.publications.length+j]? = some (pos,p) ∧ final.leaves[pos]? = some p.commitment := by
  obtain ⟨cs,ps,leaves,entries⟩ := trace_prefixes later
  obtain ⟨registered,slot⟩ := applied_publication applied atIndex
  dsimp only at *
  rw [leaves,entries,List.getElem?_append_left (List.getElem?_eq_some_iff.mp registered).choose,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose]
  exact ⟨registered,slot⟩

/-- A historical proof for an opened selected nullifier row either matches
the catalog entry at this position or supplies a Merkle input collision on the
actual prefix. The matched body includes the presented sender, addressed
recipient and payload. The receiver key alone enters the nullifier preimage. -/
theorem opened_message_or_collision {D : Type} {h : Hashing D} {keys hash rootId s}
    {body : Body} {rho pos path row} (valid : CatalogOK s)
    (opened : SettlementSpend.OpensRow h keys hash rootId s.leaves (.message body rho pos path) row) :
    (s.publications.lookup pos = some ⟨body,rho⟩ ∧
      s.leaves[pos]? = some (SpendBinding.publication body rho) ∧
      row.1 = hash (.message (keys body.to.1) (SpendBinding.publication body rho) pos)) ∨
    BranchCollision h s.leaves (SpendBinding.publication body rho) pos path := by
  obtain ⟨root,proof,known,rfl⟩ := opened
  rcases SpendBinding.historical_membership_or_collision (h := h)
    (c := SpendBinding.publication body rho) ⟨root,proof,known⟩ with hit | bad
  · left
    refine ⟨?_,hit,rfl⟩
    rw [catalog_lookup valid,hit]
    cases rho <;> rfl
  · exact .inr bad

theorem symbolic_message_at {log body rho k path} {p : Publication}
    (checked : SpendBinding.Admitted SpendBinding.symbolic log (.message body rho k path))
    (slot : log[k]? = some p.commitment) : (⟨body,rho⟩ : Publication) = p := by
  have hit := SpendBinding.symbolic_member_leaf checked
  have same := congrArg opening (Option.some.inj (hit.symm.trans slot))
  rw [opening_commitment] at same
  cases rho <;> exact Option.some.inj same

theorem symbolic_opened_message {keys hash rootId s body rho pos path row} (valid : CatalogOK s)
    (opened : SettlementSpend.OpensRow SpendBinding.symbolic keys hash rootId s.leaves
      (.message body rho pos path) row) :
    s.publications.lookup pos = some ⟨body,rho⟩ ∧
    s.leaves[pos]? = some (SpendBinding.publication body rho) ∧
    row.1 = hash (.message (keys body.to.1) (SpendBinding.publication body rho) pos) := by
  exact (opened_message_or_collision valid opened).resolve_right SpendBinding.symbolic_no_branch_collision

/-- At a position identified at actual insertion, a later opened spend binds
to that issued body and its clear/sealed opening, even when nothing is known
about the older catalog or the kinds of the unrelated note leaves. -/
theorem opened_at_issued_position {D : Type} {h : Hashing D} {keys hash rootId rootOf}
    {r s d staged receipt j p choices acts final body rho path row}
    (applied : Applied r s d staged receipt) (issued : d.published[j]? = some p)
    (later : SettlementSpend.Trace h keys hash rootId rootOf staged choices acts final)
    (opened : SettlementSpend.OpensRow h keys hash rootId final.leaves
      (.message body rho (s.leaves.length+d.notes.length+j) path) row) :
    let k := s.leaves.length+d.notes.length+j
    (body = p.body ∧ rho = p.randomness ∧
      row.1 = hash (.message (keys p.body.to.1) p.commitment k) ∧
      final.publications[s.publications.length+j]? = some (k,p)) ∨
    BranchCollision h final.leaves (SpendBinding.publication body rho) k path := by
  obtain ⟨root,proof,known,rfl⟩ := opened
  obtain ⟨entry,leaf⟩ := published_through_trace applied issued later
  rcases SpendBinding.historical_membership_or_collision (h := h)
    (c := SpendBinding.publication body rho) ⟨root,proof,known⟩ with hit | conflict
  · have equal := congrArg opening (Option.some.inj (hit.symm.trans leaf))
    rw [opening_commitment] at equal
    have same : (⟨body,rho⟩ : Publication) = p := by
      cases rho <;> exact Option.some.inj equal
    subst p
    exact .inl ⟨rfl,rfl,rfl,entry⟩
  · exact .inr conflict

end LEE.V041.PublicationIdentity
