import PreparedSettlement
import ComponentWireScriptAgreement

/-! At a genuine prepared boundary, interaction with an unread-script peer
and tagged public execution produce the same complete public state/log or
failure class. The short-circuiting raw endpoint loses actor and offset on a
handler error; the independent diagnostic endpoint records those separately.
-/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement
open FlatRefinement WorkStack
open Component.WireScript (Cause)

namespace ScriptReceipt
/-- The private-only tagged diagnostics are left verbatim. They do not occur
in a tagged public run. -/
abbrev Error := Cause Unit ⊕ Tagged.Error
abbrev Result := Except Error Side

def tagClass : Tagged.Error → Error
  | .handler _ => .inl (.handler ())
  | .missingSender => .inl .credentials
  | .boundaryMismatch _ | .crossMessageMismatch _ | .incompleteBoundary => .inl .wire
  | err => .inr err

def charged : Error → Bool
  | .inl .credentials => false
  | .inl .wire | .inl (.handler _) => true
  | .inr err => (fault err).charged

theorem charge_preserved (err : Tagged.Error) : charged (tagClass err) = (fault err).charged := by
  cases err <;> rfl

def tagged : Except Tagged.Error Side → Result
  | .error e => .error (tagClass e)
  | .ok s => .ok s

def fromEndpoint : IdealReplay.Observation → Result
  | .error (.inl e) => .error (tagClass e)
  | .error (.inr d) => .error (.inl (Component.WireScript.diagnosticCause d))
  | .ok s => .ok s

def fromScript (prior : List (Call × Nat)) :
    Except (Cause Unit) (List Event × Component.SideCells side true (fun _ => Nat)) → Result
  | .error e => .error (.inl e)
  | .ok (events,cells) => .ok ⟨fun n => cells ⟨.visible n,rfl⟩,prior ++ events.map logEntry⟩

private theorem project (prior : List (Call × Nat)) :
    fromScript prior ∘ Component.WireScript.mapError Component.WireScript.diagnosticCause =
      fromEndpoint ∘ IdealReplay.observe prior := by
  funext out
  cases out with
  | ok p => obtain ⟨_,_⟩ := p; rfl
  | error d => obtain ⟨_,kind⟩ := d; cases kind <;> rfl

/-- Supply the exact private preparation to the independent script. Its peer
has only the live public cells and the ordinary public actor handlers. -/
noncomputable def composed (g : Guest) (pre : SettlementAtomicity.Ledger) (p : Preparation) : Part Result :=
  let s := publicSide pre
  let raw := Component.WireScript.raw side (fun a => program (erase g) a.val)
    (localState true s).cells (ports p.word) (request p.receiver p.message)
  (raw.map (Component.WireScript.observe side)).map (fromScript s.inputs)

end ScriptReceipt

/-- No public-execution or termination hypothesis. Any validation head may be
tested. All successful writes and ordered input/pre-state entries are retained,
and the error projection preserves the tag's fee-eligibility distinction. -/
theorem prepared_script_agreement (g : Guest) (pre : SettlementAtomicity.Ledger) (p : Preparation)
    (fixed : p.Valid g) :
    ScriptReceipt.composed g pre p =
      (Tagged.publicRun (erase g) (publicSide pre) p.word).map ScriptReceipt.tagged := by
  dsimp only [ScriptReceipt.composed]
  rw [Component.WireScript.script_agreement,Part.map_map,ScriptReceipt.project,← Part.map_map]
  change Part.map _ (IdealReplay.independent (erase g) (publicSide pre) p.word) = _
  rw [IdealReplay.independent_eq_tagged _ _ _ fixed.authentic,Part.map_map]
  congr 1
  funext v
  cases v <;> rfl

end LEE.V041.ReplaySettlement
