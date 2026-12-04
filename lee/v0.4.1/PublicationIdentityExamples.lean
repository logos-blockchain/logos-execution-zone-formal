import PublicationIdentity

/-! Two actual selected/applied batches issue the identical sealed publication.
Each batch appends an account note before it. A subsequent transaction consumes
the occurrence at position 1 under its earlier root and the occurrence at 3
under the current root. The model's root IDs and nullifier function below name
the test witnesses. -/
set_option autoImplicit false
namespace LEE.V041.PublicationIdentity.Examples
open SpendBinding (Commitment Body Digest Preimage Action symbolic)
open SettlementAtomicity (Ledger Publication Tx Stage)
open SettlementSpend (Trace OpensRow Witnesses)

private def body : Body := ⟨(4,6),(9,8),[42]⟩
private def p : Publication := ⟨body,some 5⟩
private def note (n : Nat) : Commitment := .account n ⟨1,[7]⟩
private def rootId : Digest → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node a b => rootId a + rootId b
private def rootOf (cs : List Commitment) := cs.length
private def keys (n : Nat) := n+1
private def hash : Preimage → Nat
  | .message k c pos => (if c = p.commitment then 100 else 900) + k + pos
  | .update (.account n _) k => 1000+n+k
  | _ => 0

private def initial : Ledger := {roots := [0]}
private def replay : SettlementAtomicity.Replay := fun _ => []

private def issue (n : Nat) : Tx :=
  {journal := {notes := [note n], spends := [(1000+n+keys n,0)], privatePublished := [p]}}

private def choice (s : Ledger) (tx : Tx) := SettlementAtomicity.select s replay tx
private def run (s : Ledger) (tx : Tx) := SettlementAtomicity.settle rootOf s s replay tx
private def post (s : Ledger) (tx : Tx) := SettlementAtomicity.durable s (run s tx)
private def one := post initial (issue 1)
private def two := post one (issue 2)

private def account (n : Nat) : Action Digest := .account (.init n .empty)
private def old : Action Digest := .message body (some 5) 1 [.leaf (note 1)]
private def current : Action Digest := .message body (some 5) 3
  [.leaf (note 2),.node (.leaf (note 1)) (.leaf p.commitment)]
private def claim : Tx := {journal := {notes := [.dummy 11,.dummy 13], spends := [(111,2),(113,4)]}}

private abbrev History := Trace symbolic keys hash rootId rootOf initial

private theorem issuance_history :
    History [choice one (issue 2),choice initial (issue 1)] [account 2,account 1] two := by
  have h : History [] [] initial := .initial
  have a : Witnesses symbolic keys hash rootId initial (choice initial (issue 1)) (run initial (issue 1)) [account 1] := by
    refine ⟨_,rfl,.cons ?_ .nil⟩
    exact ⟨.empty,rfl,⟨[],[],0,rfl,by decide,rfl⟩,rfl⟩
  have b : Witnesses symbolic keys hash rootId one (choice one (issue 2)) (run one (issue 2)) [account 2] := by
    refine ⟨_,rfl,.cons ?_ .nil⟩
    exact ⟨.empty,rfl,⟨[],[note 1,p.commitment],0,rfl,by decide,rfl⟩,rfl⟩
  exact (h.record_settlement initial replay (issue 1) a).record_settlement one replay (issue 2) b

private theorem older : OpensRow symbolic keys hash rootId two.leaves old (111,2) := by
  refine ⟨.node (.leaf (note 1)) (.leaf p.commitment),rfl,?_,rfl⟩
  exact ⟨[note 1,p.commitment],[note 2,p.commitment],1,rfl,by decide,rfl⟩

private theorem newer : OpensRow symbolic keys hash rootId two.leaves current (113,4) := by
  refine ⟨.node (.node (.leaf (note 1)) (.leaf p.commitment))
    (.node (.leaf (note 2)) (.leaf p.commitment)),rfl,?_,rfl⟩
  exact ⟨[note 1,p.commitment,note 2,p.commitment],[],2,rfl,by decide,rfl⟩

/-- Both visits to the same body survive catalog lookup. Neither account-note
gap is a publication. The two proof paths anchor to different recorded roots
and both spends occur in the actual selected receipt. -/
theorem two_positions_two_roots :
    History [choice two claim,choice one (issue 2),choice initial (issue 1)]
      [old,current,account 2,account 1] (post two claim) ∧
    two.publications = [(1,p),(3,p)] ∧
    two.publications.lookup 0 = none ∧ two.publications.lookup 2 = none ∧
    fromPosition two 2 = [(3,p)] ∧
    two.roots = [4,2,0] ∧ (post two claim).spent = [111,113,1005,1003] := by
  have evidence : Witnesses symbolic keys hash rootId two (choice two claim) (run two claim) [old,current] :=
    ⟨_,rfl,.cons older (.cons newer .nil)⟩
  exact ⟨issuance_history.record_settlement two replay claim evidence,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem valid : CatalogOK two := by
  apply trace_catalog issuance_history (show CatalogOK initial by rfl)
  intro chosen mem d sel
  rcases List.mem_cons.mp mem with rfl | mem
  · cases sel; intro c hc; change c ∈ [note 2] at hc; cases List.mem_singleton.mp hc; rfl
  · rcases List.mem_singleton.mp mem with rfl
    cases sel; intro c hc; change c ∈ [note 1] at hc; cases List.mem_singleton.mp hc; rfl

/-- A claim at the old occurrence cannot switch sender, recipient, payload
or sealing randomness, even if its nullifier and root are left existential. -/
theorem old_claim_identifies_body {b rho path row}
    (opened : OpensRow symbolic keys hash rootId two.leaves (.message b rho 1 path) row) :
    b = body ∧ rho = some 5 ∧ row.1 = 111 := by
  obtain ⟨hit,_,nf⟩ := symbolic_opened_message valid opened
  have found : two.publications.lookup 1 = some p := rfl
  have same := Option.some.inj (hit.symm.trans found)
  cases same
  exact ⟨rfl,rfl,nf⟩

end LEE.V041.PublicationIdentity.Examples
