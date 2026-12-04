import FlatRefinement
import FlatOrigins
import FlatSplitReplay
import FlatSplitPrivate

/-! # Private prediction and public replay agree with the flat release executor

Finite successful private roots, canonical synchronous calls, fixed placement,
staged actor cells and unrestricted finite reentry. The same exact boundary
word, including both kinds of subtree close, is shared by the two split modes.
The input and successor sides include their respective ordered handler logs.
-/
set_option autoImplicit false
namespace LEE.V041.FlatSplit
open WorkStack (Handler Call Side Token)
open FlatWorkStack (Accepted)
open FlatRefinement (some_groups_iff_plays)

/-- Raw public replay receives the named sender of a proven call. The private
preparation supplies the opposite-placement origin invariant on that input. -/
theorem PrivatePart.publicOrigins {h receiver message s groups w u}
    (prepared : PrivatePart h receiver message s groups w u) : FlatRefinement.PublicOrigins w :=
  FlatRefinement.private_side_publicOrigins (private_iff_sideAccepts.mp prepared).1

theorem private_root_mode_agreement {h receiver message s t groups w u v} :
    Accepted h receiver message s t groups w u v ↔
      PrivatePart h receiver message s groups w u ∧ Replay h t w v := by
  constructor
  · intro whole
    obtain ⟨left,right⟩ := some_groups_iff_plays.mp ⟨_,whole⟩
    exact ⟨private_iff_sideAccepts.mpr ⟨left,accepted_consumes whole⟩,
      replay_of_sideAccepts right⟩
  · rintro ⟨prepared,replayed⟩
    obtain ⟨left,consumes⟩ := private_iff_sideAccepts.mp prepared
    obtain ⟨actual,whole⟩ := some_groups_iff_plays.mpr
      ⟨left,(replay_iff_sideAccepts prepared.publicOrigins).mp replayed⟩
    cases consumes.unique (accepted_consumes whole)
    exact whole

/-- Once this private part is prepared, at any candidate public head the public
checker succeeds exactly for the corresponding flat whole execution with the
same rows, same complete word, and same private observations and successor. -/
theorem prepared_word_across_heads {h receiver message s groups w u}
    (prepared : PrivatePart h receiver message s groups w u) (live finalPublic : Side) :
    Replay h live w finalPublic ↔ Accepted h receiver message s live groups w u finalPublic :=
  ⟨fun replay => private_root_mode_agreement.mpr ⟨prepared,replay⟩,
   fun whole => (private_root_mode_agreement.mp whole).2⟩

end LEE.V041.FlatSplit
