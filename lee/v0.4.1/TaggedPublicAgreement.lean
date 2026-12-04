import TaggedPublicIndex
import TaggedPublicScan

/-! The cursor-based public executor and the raw burst scanner accept the same
finished runs. This includes raw calls carrying a named public sender. -/
set_option autoImplicit false
namespace LEE.V041.Tagged

theorem public_success_iff {h s w v} :
    .ok v ∈ publicRun h s w ↔ FlatSplit.Replay h s w v :=
  PublicControl.public_iff_control.trans (PublicControl.root_run_iff_replay h s w v)

end LEE.V041.Tagged
