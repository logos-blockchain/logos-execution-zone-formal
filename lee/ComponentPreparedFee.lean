import ComponentWireAttempt

/-! Fee eligibility at the prepared public endpoint. The stage that produces
a refusal determines who may be asked to pay. An actor refusal, a disagreement
with the scheduled interaction, or a publication that lacks recovery support
is a failure of the attempted execution. A malformed offer, failed admission,
or a failed collection check yields no authority to collect. -/
set_option autoImplicit false
namespace LEE.Component.PreparedFee

inductive Cause (E : Type) where
  | execution (detail : E)
  | publication (detail : E)
  | malformed (detail : E)
  | gate (detail : E)
  deriving DecidableEq, Repr

def Cause.detail {E : Type} : Cause E → E
  | .execution e | .publication e | .malformed e | .gate e => e

def eligible {E : Type} : Cause E → Bool
  | .execution _ | .publication _ => true
  | .malformed _ | .gate _ => false

/-- The endpoint supplies the diagnostic, independently of the ledger's
error numbering. The detail translation cannot affect eligibility. -/
def ofDiagnostic {A E F : Type} (explain : WireAttempt.Diagnostic A E → F)
    (d : WireAttempt.Diagnostic A E) : Cause F :=
  match d.kind with
  | .handler .. | .boundaryMismatch | .crossMessageMismatch | .incompleteBoundary =>
    .execution (explain d)
  | .missingSender | .invalidOrigin | .protocol => .malformed (explain d)

@[simp] theorem detail_ofDiagnostic {A E F : Type} (f : WireAttempt.Diagnostic A E → F)
    (d : WireAttempt.Diagnostic A E) : (ofDiagnostic f d).detail = f d := by
  obtain ⟨_,k⟩ := d
  cases k <;> rfl

end LEE.Component.PreparedFee
