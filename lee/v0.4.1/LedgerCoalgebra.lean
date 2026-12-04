import ComponentCoalgebra
import PaymentHistory

/-! The same-head ledger comparison is a Mathlib coalgebra morphism.
Two invariant carriers give subcoalgebras of their respective release models. -/
set_option autoImplicit false
namespace LEE.V041.PreparedLedger
open Component.PartialCoalgebra

def releaseToAtomic (c : Context) : Hom (release c) (atomic c) :=
  homOfCommutes id (ledger_hom c)

theorem unique_spends_invariant (c : Context) : Invariant (release c) (fun s => s.spent.Nodup) :=
  (invariant_iff_history ..).mpr fun _ _ _ _ initial ran => spent_once initial ran

/-- The inclusion has identity on all receipts, including a rejection that
emits no spend and leaves its starting ledger intact. -/
def uniqueSpendsInclusion (c : Context) :
    Hom (restrict (release c) _ (unique_spends_invariant c)) (release c) :=
  inclusion ..

end LEE.V041.PreparedLedger

namespace LEE.V041.PaymentHistory
open Component.PartialCoalgebra

def Funded (s : Ledger) : Prop := ∃ b, s = ledger b

theorem funded_invariant : Invariant release Funded := by
  rintro _ i receipt t ⟨b,rfl⟩ ran
  rw [release_refines b i] at ran
  simp only [ideal,Part.map_some,Part.mem_some_iff] at ran
  exact ⟨_,(Prod.mk.inj (Except.ok.inj ran)).2⟩

def fundedInclusion : Hom (restrict release Funded funded_invariant) release :=
  inclusion ..

theorem inventory_on_subcoalgebra (s : Subtype Funded) : inventory s.val = some 20 := by
  obtain ⟨b,h⟩ := s.property
  exact h ▸ (balances b).2.2.2

end LEE.V041.PaymentHistory
