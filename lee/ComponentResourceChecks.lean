import ComponentResourceLedger

/-! Ordered admission checks on the abstract settlement resources. A publication
carries an optional address requiring a recovery binding. Check order is
observable because a failed application returns its first refusal. -/
set_option autoImplicit false
namespace LEE.Component.ResourceLedger.Checks

structure Errors (Addr Root Nf F : Type) where
  spent : Nf → F
  unknown : Root → F
  duplicate : F
  usedBinding : Addr → F
  unsupported : Addr → F
  unboundAtApply : Addr → F

variable {Addr Leaf Root Nf Key F : Type}

/-- The first clear recipient lacking both a new binding and an established
one. Other publications do not require a lookup. -/
def unbound [DecidableEq Addr] (prior : Addr → Option Key) (new : List (Addr × Key)) :
    List (Option Addr) → Option Addr
  | [] => none
  | none :: rest => unbound prior new rest
  | some dst :: rest =>
    if (new.lookup dst).isNone && (prior dst).isNone then some dst else unbound prior new rest

def support [DecidableEq Addr] (err : Errors Addr Root Nf F) (s : State Addr Leaf Root Nf Key)
    (new : List (Addr × Key)) (pubs : List (Option Addr)) : Option F :=
  (unbound s.bindings new pubs).map err.unsupported

/-- Resolve each spend against the old spent set and its own claimed root.
The first bad row wins; a later bad row cannot mask it. -/
def spendFault [DecidableEq Nf] [DecidableEq Root] (err : Errors Addr Root Nf F)
    (spent : List Nf) (roots : List Root) : List (Nf × Root) → Option F
  | [] => none
  | (nf,root) :: rest => if nf ∈ spent then some (err.spent nf)
    else if root ∉ roots then some (err.unknown root) else spendFault err spent roots rest

/-- Each freshly accepted address is available to the subsequent duplicate
check, in addition to preexisting entries in the original lookup table. -/
def bindingFault [DecidableEq Addr] (err : Errors Addr Root Nf F)
    (prior : Addr → Option Key) (seen : List Addr) : List (Addr × Key) → Option F
  | [] => none
  | (addr,_) :: rest => if addr ∈ seen || (prior addr).isSome then some (err.usedBinding addr)
    else bindingFault err prior (addr :: seen) rest

def preflight [DecidableEq Addr] [DecidableEq Root] [DecidableEq Nf] (err : Errors Addr Root Nf F)
    (s : State Addr Leaf Root Nf Key) (spends : List (Nf × Root)) (new : List (Addr × Key))
    (pubs : List (Option Addr)) : Option F :=
  (spendFault err s.spent s.roots spends).orElse fun _ =>
    if !(spends.map Prod.fst).Nodup then some err.duplicate
    else (bindingFault err s.bindings [] new).orElse fun _ =>
      (unbound s.bindings new pubs).map err.unboundAtApply

def freshNote [DecidableEq Leaf] (s : State Addr Leaf Root Nf Key) (note : Leaf) (stale : F) : Option F :=
  if note ∈ s.registered then some stale else none

end LEE.Component.ResourceLedger.Checks
