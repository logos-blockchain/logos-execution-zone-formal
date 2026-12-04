import ComponentBekic
import ComponentExamples

/-! Finite and divergent checks of two-state elimination. -/
set_option autoImplicit false
namespace LEE.PartialIteration.Examples

private def left : Bool → Part (Nat ⊕ (Bool ⊕ Nat))
  | true => Part.some (.inr (.inr 2))
  | false => Part.some (.inl 7)

private def right : Nat → Part (Nat ⊕ (Bool ⊕ Nat))
  | 2 => Part.some (.inr (.inr 1))
  | 1 => Part.some (.inr (.inl false))
  | _ => Part.none

/-- The right side continues from 2 to 1 before handing control back to
the left, which returns 7. At right state 0 the transition itself is undefined. -/
theorem consecutive_right_turns :
    exitRight right 2 = Part.some (.inr false) ∧
    iterate (Sum.elim left right) (.inl true) = Part.some 7 ∧
    iterate (Sum.elim left right) (.inr 0) = Part.none := by
  have exited : exitRight right 2 = Part.some (.inr false) := by
    apply Part.eq_some_iff.mpr
    exact PFun.mem_fix_iff.mpr (.inr ⟨1,Part.mem_some _,PFun.fix_stop (Part.mem_some _)⟩)
  refine ⟨exited,?_,?_⟩
  · rw [bekic,Sum.elim_inl]
    have block : eliminateRight left right true = Part.some (.inr false) := by
      simpa only [eliminateRight,left,Part.bind_some] using exited
    have done : eliminateRight left right false = Part.some (.inl 7) := by
      simp only [eliminateRight,left,Part.bind_some]
      rfl
    apply Part.eq_some_iff.mpr
    exact PFun.mem_fix_iff.mpr (.inr ⟨false,block ▸ Part.mem_some _,PFun.fix_stop (done ▸ Part.mem_some _)⟩)
  · rw [fixpoint]
    simp [right]

end LEE.PartialIteration.Examples

namespace LEE.Component.PairedInteraction.Examples
open LEE.Component.Examples

/-- Fused execution retains the complete eight-edge callback transcript, the
five chronological observations and the final staged cells. -/
theorem eight_edges :
    ∃ q, .ok (Callback.expected,q) ∈ run Callback.participants (fun r => Callback.side r.target)
        Callback.initial Callback.root ∧
      (q false).stack = [] ∧ (q true).stack = [] ∧
      (q false).cells ⟨.p0,rfl⟩ = true ∧ (q true).cells ⟨.v,rfl⟩ = 4 ∧
      (q false).cells ⟨.p1,rfl⟩ = 7 ∧ (q true).cells ⟨.v2,rfl⟩ = () := by
  rw [← interact_eq]
  exact Callback.eight_edges

/-- Each side completes its individual turn, but the fused pair computation
remains undefined for either root owner. -/
theorem infinite_bounce (b : Bool) (s : PairState Bounce.State) (empty : (s b).stack = []) :
    run Bounce.participants Request.target s ⟨b,()⟩ = Part.none := by
  rw [← interact_eq]
  exact Bounce.infinite_bounce b s empty

end LEE.Component.PairedInteraction.Examples
