import TaggedPublicAgreement
import TaggedPrivateAgreement
import TaggedWhole
import FlatSplitAgreement

/-! # Mode agreement for the three release-shaped executors

The root is private and handlers use canonical synchronous delivery and numeric
actor cells. The equality observes the callback groups, both boundary directions
and returns, the two final stores and the ordered input logs on both sides. -/
set_option autoImplicit false
namespace LEE.V041.Tagged

theorem mode_agreement {h receiver message s t groups w u v} :
    .ok ⟨u,v,⟨groups,[],[]⟩,w⟩ ∈ wholeRun h receiver message s t ↔
      .ok (w,u) ∈ privateRun h receiver message s groups ∧ .ok v ∈ publicRun h t w := by
  rw [whole_success_iff,private_success_iff,public_success_iff,FlatSplit.private_root_mode_agreement]

/-- At the tag's own whole-preview interface the caller observes the prediction
groups. Private preparation produces a boundary that can be replayed to the
same public result exactly for the groups accepted by that preview. -/
theorem preview_iff_split {h receiver message s t groups u v} :
    .ok ⟨u,v,⟨groups,[],[]⟩,[]⟩ ∈ wholePreview h receiver message s t ↔
      ∃ w, .ok (w,u) ∈ privateRun h receiver message s groups ∧ .ok v ∈ publicRun h t w :=
  preview_iff_observed.trans (exists_congr fun _ => mode_agreement)

end LEE.V041.Tagged
