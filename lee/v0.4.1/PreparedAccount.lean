import SettlementAtHead
import NativeCreditWire

/-! A regular private account update with one native-format cell, one account action
and no padding. The historical prefix interprets the supplied path in the symbolic
commitment tree. Key derivation, the nullifier hash and the keyed nonce transition
are parameters. The account owner is the canonical private root of the preparation. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement.AccountUpdate
open SpendBinding (Account Commitment Digest Preimage)
open NativeCreditWire (balanceCell readBalance limit)
open FlatRefinement (ports side request)

structure Opening where
  previous : Account
  position : Nat
  siblings : List Digest
  prefixLength : Nat

def Opening.anchor (w : Opening) (leaves : List Commitment) :=
  SpendBinding.tree (leaves.take w.prefixLength) 0 w.siblings.length

def nullifier (hash : Preimage → Nat) (key owner : Nat) (w : Opening) :=
  hash (.update (.account owner w.previous) key)

def successor (advance : Nat → Nat → Nat) (key : Nat) (p : Preparation) (w : Opening) : Account :=
  ⟨advance key w.previous.nonce,balanceCell (p.final.state p.receiver)⟩

/-- The path opens the predecessor at its historical position. All new private
activations must belong to the witnessed owner. Chain admission, signer checks and
binding evidence are external. The output determines the entire note and spend lists. -/
def envelope? (hash : Preimage → Nat) (rootId : Digest → Nat) (advance : Nat → Nat → Nat)
    (key : Nat) (p : Preparation) (w : Opening) (leaves : List Commitment)
    (signers bindings : List (Nat × Nat)) (admission : Option SettlementAtomicity.Fault) : Option Envelope :=
  if (leaves.take w.prefixLength).length ≤ 2 ^ w.siblings.length ∧
      SpendBinding.verify (.account p.receiver w.previous) w.position w.siblings =
        some (w.anchor leaves) ∧
      readBalance w.previous.data = some (p.initial.state p.receiver) ∧
      (p.final.inputs.drop p.initial.inputs.length).all (fun entry => entry.1.receiver == p.receiver) ∧
      p.final.state p.receiver ≤ limit then
    some { admission, signers, bindings, notes := [.account p.receiver (successor advance key p w)],
           spends := [(nullifier hash key p.receiver w,rootId (w.anchor leaves))] }
  else none

/-- On main, the opened predecessor occurs at its original physical position and
its nullifier goes into the spent set. The first new physical leaf commits the final
private cell of the matching whole run. Only that note enters the note registry.
Later public and private publications can still append further physical leaves. -/
theorem prepared_account_at_head {hash rootId advance key p w head signers bindings admission env}
    {program g root feeLimit final xs}
    (prepared : p.Valid g)
    (opened : envelope? hash rootId advance key p w head.leaves signers bindings admission = some env)
    (main : .main (final,xs) ∈ settle program g root head head feeLimit p env) :
    ∃ events, .ok (⟨ports p.word,events⟩,Refinement.cells p.final (publicSide final)) ∈
        Component.Whole.execute side (FlatRefinement.program (erase g))
          (Refinement.cells p.initial (publicSide head)) (request p.receiver p.message) ∧
      head.leaves[w.position]? = some (.account p.receiver w.previous) ∧
      readBalance w.previous.data = some (p.initial.state p.receiver) ∧
      final.leaves[head.leaves.length]? = some (.account p.receiver (successor advance key p w)) ∧
      readBalance (successor advance key p w).data = some (p.final.state p.receiver) ∧
      final.registered = .account p.receiver (successor advance key p w) :: head.registered ∧
      nullifier hash key p.receiver w ∉ head.spent ∧
      final.spent = nullifier hash key p.receiver w :: head.spent := by
  unfold envelope? at opened
  split at opened
  next checks =>
    obtain ⟨_,path,initial,_,fits⟩ := checks
    cases opened
    obtain ⟨events,whole,_,_⟩ := prepared_main_at_head prepared main
    obtain ⟨_,_,_,_,applied⟩ := main_iff.mp main
    have atPrefix := (SpendBinding.membership_binds_position path).1
    have atHead : head.leaves[w.position]? = some (.account p.receiver w.previous) := by
      rw [← List.take_append_drop w.prefixLength head.leaves]
      obtain ⟨within,_⟩ := List.getElem?_eq_some_iff.mp atPrefix
      exact (List.getElem?_append_left within).trans atPrefix
    have leaf := applied.leaves
    change final.leaves = head.leaves ++ ([_] ++ _) at leaf
    refine ⟨events,whole,atHead,initial,?_,NativeCreditWire.read_balance fits,applied.registered,?_,applied.spent⟩
    · simp [leaf]
    · exact ((SettlementAtomicity.preflight_spends applied.checked).2 _ (List.mem_singleton_self _)).1
  next => contradiction

end LEE.V041.ReplaySettlement.AccountUpdate
