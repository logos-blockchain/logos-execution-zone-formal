import FlatWholeAgreement
import FlatPlayPartition

/-! Exact-wire refinement of finite private-root execution through reentry. -/
set_option autoImplicit false
namespace LEE.V041.FlatRefinement

/-- Keeping the exact wire and both staged input logs, the tagged whole agenda
realizes every rooted ideal success for the adapted release handler and cells. -/
theorem some_groups_iff_component {h receiver message s t w u v} :
    (∃ groups, FlatWorkStack.Accepted h receiver message s t groups w u v) ↔
      ∃ events, .ok (⟨ports w,events⟩, Refinement.cells u v) ∈
          Component.Whole.execute side (program h) (Refinement.cells s t) (request receiver message) ∧
        u.inputs = s.inputs ++ sideLog false events ∧ v.inputs = t.inputs ++ sideLog true events :=
  FlatWhole.agreement

/-- The independently run private and public components both accept precisely
the complete word emitted by the tagged whole model, with their own staged
receive logs and final cells. Either side may reenter the other at any depth. -/
theorem some_groups_iff_plays {h receiver message s t w u v} :
    (∃ groups, FlatWorkStack.Accepted h receiver message s t groups w u v) ↔
      SideAccepts h false (some (request receiver message)) s w u ∧ SideAccepts h true none t w v :=
  some_groups_iff_component.trans (whole_iff_sideAccepts ..)

/-- A specified set of prediction groups must also agree with the release's
innermost-open-group bookkeeping on the very same translated wire. -/
theorem accepted_iff_plays {h receiver message s t groups w u v} :
    FlatWorkStack.Accepted h receiver message s t groups w u v ↔
      FlatWorkStack.Book.empty.read w = ⟨groups, [], []⟩ ∧
      SideAccepts h false (some (request receiver message)) s w u ∧ SideAccepts h true none t w v := by
  constructor
  · intro run
    exact ⟨(FlatWorkStack.Run.book run).symm, some_groups_iff_plays.mp ⟨groups,run⟩⟩
  · rintro ⟨book, plays⟩
    obtain ⟨actual, run⟩ := some_groups_iff_plays.mpr plays
    have same := congrArg FlatWorkStack.Book.rows ((FlatWorkStack.Run.book run).trans book)
    change actual = groups at same
    exact same ▸ run

end LEE.V041.FlatRefinement
