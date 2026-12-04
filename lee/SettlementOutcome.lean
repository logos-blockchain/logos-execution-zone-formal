/-! # The selected settlement effect

A charged revert carries the fallback effect that was accepted. Rejection may
report an error and has no effect to apply. Receipts and journals can retain
observations in addition to this choice of effect.
-/
set_option autoImplicit false
namespace LEE.Settlement

inductive Outcome (E A : Type) where
  | main (value : A)
  | reverted (cause : E) (value : A)
  | rejected (cause : E)

def Outcome.value? {E A : Type} : Outcome E A → Option A
  | .main a | .reverted _ a => some a
  | .rejected _ => none

end LEE.Settlement
