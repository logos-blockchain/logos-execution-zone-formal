/-! Ordered payloads emitted by a handler or observed in a settlement receipt. -/
set_option autoImplicit false
namespace LEE.Component.SettlementOutput

structure Effects (Event Publication : Type) where
  events : List Event := []
  publications : List Publication := []
  deriving DecidableEq, Repr

end LEE.Component.SettlementOutput
