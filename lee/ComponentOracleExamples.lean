import ComponentOracle
import ComponentExamples
import ComponentPartition

/-! # Fuel, callbacks and failure in the executable frame oracle -/
set_option autoImplicit false
namespace LEE.Component.Examples

namespace Callback

/-- The five deliveries create six frames including the outer transaction frame.
After five activations and six closes, one fuel unit remains necessary to observe
completion. The final callback reads the value written before the nested call. -/
theorem oracle_callback_completion :
    Oracle.runAt handler initialCell root 11 = .exhausted ∧
    (match Oracle.runAt handler initialCell root 12 with
     | .finished ticks final =>
       ticks.filterMap id =
         [(⟨.p0, none, .root⟩, 0), (⟨.v, some .p0, .visit⟩, 3),
          (⟨.p1, some .v, .c1⟩, 5), (⟨.v2, some .p1, .quiet⟩, 9),
          (⟨.p1, some .v, .c2⟩, 6)] ∧
       final .p0 = ⟨.p0,true⟩ ∧ final .v = ⟨.v,4⟩ ∧
       final .p1 = ⟨.p1,7⟩ ∧ final .v2 = ⟨.v2,()⟩
     | _ => False) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive NestedFailure where
  | refused
  | unexpectedDelivery

private def refuseNested : Handlers Actor Message Nat NestedFailure Cell := fun a s d =>
  if d = nested then .error .refused else
    match handler a s d with
    | .ok r => .ok r
    | .error _ => .error .unexpectedDelivery

/-- Three successful activations lead to a refusal at the fourth, addressed to v2
from p1. The oracle returns only that handler error. -/
theorem oracle_nested_rejection :
    Oracle.runAt refuseNested initialCell root 3 = .exhausted ∧
    Oracle.runAt refuseNested initialCell root 4 = .rejected (.handler .refused) := by
  exact ⟨rfl,rfl⟩

end Callback

namespace Bounce

private def bouncing : Handlers Bool Unit Unit Empty Cell := fun a => handler a ⟨a, rfl⟩

/-- The two total ping endpoints have no completed interaction. The same family
in the executable oracle exhausts every fuel budget, for either starting actor. -/
theorem oracle_bounce_exhausts (b : Bool) (c : Whole.Cells Cell) :
    ∀ fuel, Oracle.runAt bouncing c ⟨b,()⟩ fuel = .exhausted := by
  apply (Oracle.close_undefined_iff_all_exhausted bouncing c ⟨b,()⟩).mp
  rw [Partition.closed_partition id, Partition.partitioned]
  change Part.map _ (interact participants Request.target (Partition.initial id c) ⟨b,()⟩) = _
  rw [infinite_bounce b _ rfl, Part.map_none]

end Bounce
end LEE.Component.Examples
