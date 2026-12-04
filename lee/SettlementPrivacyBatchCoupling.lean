import SettlementPrivacyBatch

/-! # Coupling opaque primitive outputs before either journal is sorted -/
set_option autoImplicit false
namespace LEE.SettlementPrivacy.Batch

/-- Each index here denotes the original private witness position, before
either sort. Absent fee columns refer to witness zero, carrying no new input. -/
def primitive {m : Nat} (p : Proof m) : Column m → Input
  | .nf j => (p.actions j).spend
  | .cm j => (p.actions j).commitment
  | .epk j => (p.actions j).kem
  | .address => .blinded p.recovery.receiver p.recovery.opening
  | .recoveryEpk => .kem p.recovery.receiver.viewingKey p.recovery.ephemeral
  | .fallbackNf => match p.fallback with
    | some (j,_) => (p.actions j).spend
    | none => (p.actions 0).spend
  | .fallbackCommitment => match p.fallback with
    | some (j,post) => .commitment (p.actions j).owner post
    | none => (p.actions 0).commitment

/-- The challenger's side condition relates secret source occurrences without
looking at bytes, any comparison, or the resulting order in either world. -/
structure Matched {n m : Nat} (h g : History n m) : Prop where
  roots : ∀ i j, ((h i).actions j).root = ((g i).actions j).root
  payers : ∀ i, (h i).fallback.map Prod.fst = (g i).fallback.map Prod.fst
  origins : ∀ x y : Slot n m, primitive (h x.1) x.2 = primitive (h y.1) y.2 ↔
    primitive (g x.1) x.2 = primitive (g y.1) y.2

theorem render_of_primitive_eq {m : Nat} (h g : Proof m) (a b : Input ↪ Nat)
    (roots : ∀ j, (h.actions j).root = (g.actions j).root)
    (payers : h.fallback.map Prod.fst = g.fallback.map Prod.fst)
    (assigned : ∀ c, a (primitive h c) = b (primitive g c)) :
    render h a = render g b := by
  let nf := fun j => a (h.actions j).spend
  let cm := fun j => a (h.actions j).commitment
  have nfEq : nf = fun j => b (g.actions j).spend := funext fun j => assigned (.nf j)
  have cmEq : cm = fun j => b (g.actions j).commitment := funext fun j => assigned (.cm j)
  unfold render
  congr 1
  · funext j
    let spend := sortedIndex nf j
    let commit := sortedIndex cm j
    change Row.mk (a (h.actions spend).spend) (h.actions spend).root (a (h.actions spend).kem)
      (a (h.actions commit).commitment) =
      ⟨b (g.actions (sortedIndex _ j)).spend,(g.actions (sortedIndex _ j)).root,
       b (g.actions (sortedIndex _ j)).kem,b (g.actions (sortedIndex _ j)).commitment⟩
    rw [← nfEq, ← cmEq]
    exact congrArgRow (assigned (.nf spend)) (roots spend) (assigned (.epk spend)) (assigned (.cm commit))
  · exact assigned .address
  · exact assigned .recoveryEpk
  · have spend := assigned .fallbackNf
    have commit := assigned .fallbackCommitment
    cases hf : h.fallback <;> cases gf : g.fallback <;>
      simp [hf,gf] at payers ⊢
    rename_i hp gp
    simp [primitive,hf,gf] at spend commit
    exact ⟨spend, (roots hp.1).trans (congrArg (fun j => (g.actions j).root) payers),commit⟩
where
  congrArgRow {n r e c n' r' e' c' : Nat} (hn : n = n') (hr : r = r') (he : e = e') (hc : c = c') :
      Row.mk n r e c = Row.mk n' r' e' c' := by subst_vars; rfl

/-- Given any injective choice of primitive bytes on the left, the independent
pre-sort source conditions suffice to choose bytes on the right such that the
entire projected sorted histories agree literally, including all byte comparisons. -/
theorem couple_before_sort {n m : Nat} (h g : History n m) (matched : Matched h g) (a : Input ↪ Nat) :
    ∃ b : Input ↪ Nat, observe a h = observe b g := by
  let left := fun (s : Slot n m) => a (primitive (h s.1) s.2)
  let right := fun (s : Slot n m) => a (primitive (g s.1) s.2)
  have same (x y : Slot n m) : right x = right y ↔ left x = left y := by
    simpa [right,left] using (matched.origins x y).symm
  obtain ⟨π,acts⟩ := finite_renaming right left same (allSlots n m)
  refine ⟨a.trans π.toEmbedding,?_⟩
  funext i
  apply render_of_primitive_eq _ _ _ _ (matched.roots i) (matched.payers i)
  intro c
  exact (acts (i,c) (mem_allSlots _)).symm

end LEE.SettlementPrivacy.Batch
