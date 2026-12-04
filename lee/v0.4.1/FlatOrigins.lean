import FlatRefinementCore
import ComponentWireOrigin

/-! # Proven ingress on the release's canonical private-root boundary -/
set_option autoImplicit false
namespace LEE.V041.FlatRefinement

/-- Private preparation supplies the sender-origin guarantee that the public
executor may assume when reading a proven call. It follows from the private
play alone, including private calls issued while handling a public callback. -/
theorem private_side_publicOrigins {h receiver message s w u}
    (privateSide : SideAccepts h false (some (request receiver message)) s w u) : PublicOrigins w := by
  obtain ⟨_,play,_⟩ := privateSide
  intro d mem
  have token : (false, Component.Port.call (toDelivery (.pub d))) ∈ ports w :=
    List.mem_map_of_mem (f := encode) mem
  obtain ⟨a, sender, home⟩ := Component.WireOrigin.outgoing play (toDelivery (.pub d)) token
  cases a with
  | hidden n => exact ⟨n,sender⟩
  | visible n => contradiction

end LEE.V041.FlatRefinement
