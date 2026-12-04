import ComponentSettlement
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Prod

/-! # Factorization of the successful handler-output projection

Concatenation preserves each emitting side's order. The final observer exposes
public events and places public publications before private publications. This
describes the output of a successful play. Fee collection, admission, preflight,
rejection, and the allocation of durable publication positions are separate
settlement operations. -/
set_option autoImplicit false
namespace LEE.Component.SettlementOutput
variable {X Ev Pub : Type}

/-- Stable selection of the two local activation logs preserves multiplication
(append) separately in each coordinate. -/
def splitLog (place : X → Bool) : FreeMonoid X →* FreeMonoid X × FreeMonoid X where
  toFun xs := (FreeMonoid.ofList (xs.toList.filter place),
    FreeMonoid.ofList (xs.toList.filter (fun x => !place x)))
  map_one' := rfl
  map_mul' xs ys := by
    apply Prod.ext <;> apply FreeMonoid.toList.injective <;> exact List.filter_append _ _

/-- The side-specific effect streams have componentwise append. The private
event stream is omitted because the receipt does not expose private events. -/
abbrev OutputStreams (Ev Pub : Type) := FreeMonoid Ev × FreeMonoid Pub × FreeMonoid Pub

def localOutputs (effects : X → Effects Ev Pub) :
    (FreeMonoid X × FreeMonoid X) →* OutputStreams Ev Pub where
  toFun logs := (FreeMonoid.ofList (logs.1.toList.flatMap (fun x => (effects x).events)),
    FreeMonoid.ofList (logs.1.toList.flatMap (fun x => (effects x).publications)),
    FreeMonoid.ofList (logs.2.toList.flatMap (fun x => (effects x).publications)))
  map_one' := rfl
  map_mul' xs ys := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply FreeMonoid.toList.injective <;> exact List.flatMap_append

/-- Render once, after combining all streams of one play. -/
def render (streams : OutputStreams Ev Pub) : Effects Ev Pub :=
  ⟨streams.1.toList, streams.2.1.toList ++ streams.2.2.toList⟩

theorem localOutput_factor (effects : X → Effects Ev Pub) (publicLog privateLog : List X) :
    localOutput effects publicLog privateLog =
      render (localOutputs effects (FreeMonoid.ofList publicLog,FreeMonoid.ofList privateLog)) := rfl

theorem wholeOutput_factor (place : X → Bool) (effects : X → Effects Ev Pub) (xs : List X) :
    wholeOutput place effects xs =
      render (((localOutputs effects).comp (splitLog place)) (FreeMonoid.ofList xs)) :=
  wholeOutput_filter place effects xs

/-- Flattened observations preserve ordinary append across precisely the cuts at
which the left private and right public publication words commute. -/
theorem render_mul_iff (left right : OutputStreams Ev Pub) :
    render (left * right) =
      ⟨(render left).events ++ (render right).events,
       (render left).publications ++ (render right).publications⟩ ↔
      Commute left.2.2 right.2.1 := by
  change Effects.mk _ ((left.2.1.toList ++ right.2.1.toList) ++ (left.2.2.toList ++ right.2.2.toList)) =
    Effects.mk _ ((left.2.1.toList ++ left.2.2.toList) ++ (right.2.1.toList ++ right.2.2.toList)) ↔ _
  simp only [Effects.mk.injEq, true_and, List.append_assoc, List.append_right_inj]
  rw [← List.append_assoc, ← List.append_assoc, List.append_left_inj]
  exact ⟨fun h => h.2.symm, fun h => ⟨rfl,h.symm⟩⟩

/-- A private emission followed by a public emission already separates the
successful whole-trace projection from a homomorphism into flattened receipts. -/
theorem chronological_counterexample :
    let emit := fun b : Bool => (⟨[],[b]⟩ : Effects Unit Bool)
    let publications := fun xs => (wholeOutput id emit xs).publications
    publications ([false] ++ [true]) = [true,false] ∧
      publications [false] ++ publications [true] = [false,true] ∧
      publications ([false] ++ [true]) ≠ publications [false] ++ publications [true] := by decide

end LEE.Component.SettlementOutput
