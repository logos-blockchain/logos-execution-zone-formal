import PreparedCollectionOpening

/-! A native fee offer is admitted from the prepared word and payer cell alone.
No payer note can be opened on the empty ledger. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement.Collection.Example
open SettlementAtomicity hiding settle
open WorkStack (Call)
open NativeCreditWire (balanceCell creditBytes)

private def program : WorkStack.Actor → Nat := fun _ => 0
private def terms : Terms := ⟨⟨7,(5,11),1,4,[]⟩,9,3,fun n _ => balanceCell n,fun _ => creditBytes 3⟩
private def credit : Call := ⟨some (.hidden 7),9,0⟩
private def prepared : Preparation := ⟨7,0,⟨fun _ => 4,[]⟩,[],[.toPublic credit],⟨fun _ => 4,[]⟩⟩
private def env := offerFromWord terms program prepared {}
private def fb : Fallback := ⟨(5,11),.account 7 ⟨1,balanceCell 1⟩,⟨7,9,3⟩⟩

theorem admitted_without_opening :
    AdmittedOffer terms program prepared env ∧ env.fallback = some fb ∧
      ∀ hash rootId key, ¬OpenedOffer hash rootId key terms program prepared env [] := by
  refine ⟨offerFromWord_admitted _ _ _ _ rfl,rfl,?_⟩
  rintro _ _ _ ⟨_,opened⟩
  obtain ⟨_,_,path,_⟩ := opened fb rfl
  simpa using (SpendBinding.membership_binds_position path).1

end LEE.V041.ReplaySettlement.Collection.Example
