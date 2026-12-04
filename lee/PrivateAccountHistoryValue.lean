import PublicationInventory

/-! Independent executions of two incoming physical claims followed by a private payer's
promoted business transfer and reserve. The fallback debits the original payer. -/
set_option autoImplicit false
namespace LEE.Settlement.PrivateValue
open PublicationInventory (State project rank redeem promote addGaps)
open Value (Holding Funds Credit Run Op)

structure Terms where
  payer : Nat
  recipient : Nat
  send : Nat
  reserve : Nat

structure Input where
  position : Nat
  source : Holding Nat
  amount : Nat

def Input.credit (a : Input) (t : Terms) : Credit Nat :=
  ⟨a.source,.hidden t.payer,a.amount⟩

def Available (s : State Nat) (t : Terms) (a : Input) : Prop :=
  s.layout[a.position]? = some (some (a.credit t)) ∧ a.position ∉ s.spent

noncomputable def debit (s : State Nat) (src : Holding Nat) (n : Nat) : Funds Nat :=
  s.funds.update src (s.funds src - n)

theorem debit_split (s : State Nat) (src : Holding Nat) (n : Nat) (funded : n ≤ s.funds src) :
    s.funds = debit s src n + Finsupp.single src n := by
  ext k
  by_cases eq : src = k
  · subst k
    simp [debit,Nat.sub_add_cancel funded]
  · simp [debit,Finsupp.coe_update,Finsupp.single_apply,eq,Ne.symm eq]

noncomputable def pay (s : State Nat) (t : Terms) (dst : Holding Nat) (n : Nat) : State Nat :=
  promote s (debit s (.hidden t.payer) n) ⟨.hidden t.payer,dst,n⟩

noncomputable def claimed (s : State Nat) (t : Terms) (a b : Input) : State Nat :=
  redeem (redeem s a.position (a.credit t)) b.position (b.credit t)

noncomputable def main (s : State Nat) (t : Terms) (a b : Input) : State Nat :=
  addGaps (pay (pay (claimed s t a b) t (.public t.recipient) t.send) t .feeInbox t.reserve) 3

noncomputable def fallback (s : State Nat) (t : Terms) : State Nat :=
  addGaps (pay s t .feeInbox t.reserve) 1

def mainOps (s : State Nat) (t : Terms) (a b : Input) : List (Op Nat) :=
  [.claim (rank s.layout a.position),.claim (rank s.layout b.position),
   .transfer .promoted (.hidden t.payer) (.public t.recipient) t.send,
   .transfer .promoted (.hidden t.payer) .feeInbox t.reserve]

def fallbackOps (t : Terms) : List (Op Nat) :=
  [.transfer .promoted (.hidden t.payer) .feeInbox t.reserve]

@[simp] theorem claimed_payer (s : State Nat) (t : Terms) (a b : Input) :
    (claimed s t a b).funds (.hidden t.payer) = s.funds (.hidden t.payer) + a.amount + b.amount := by
  simp [claimed,redeem,Input.credit]

private theorem pay_payer (s : State Nat) (t : Terms) (dst : Holding Nat) (n : Nat)
    (other : dst ≠ .hidden t.payer) :
    (pay s t dst n).funds (.hidden t.payer) = s.funds (.hidden t.payer) - n := by
  simp [pay,promote,debit,Finsupp.single_apply,other]

@[simp] theorem main_payer (s : State Nat) (t : Terms) (a b : Input) :
    (main s t a b).funds (.hidden t.payer) =
      s.funds (.hidden t.payer) + a.amount + b.amount - t.send - t.reserve := by
  change (pay _ _ _ _).funds _ = _
  rw [pay_payer _ _ _ _ (by simp),pay_payer _ _ _ _ (by simp),claimed_payer]

@[simp] theorem fallback_payer (s : State Nat) (t : Terms) :
    (fallback s t).funds (.hidden t.payer) = s.funds (.hidden t.payer) - t.reserve :=
  pay_payer _ _ _ _ (by simp)

theorem main_run (grant : Holding Nat → Prop) (s : State Nat) (t : Terms) (a b : Input)
    (first : Available s t a) (second : Available s t b) (distinct : a.position ≠ b.position)
    (authorized : grant (.hidden t.payer))
    (send : t.send ≤ s.funds (.hidden t.payer) + a.amount + b.amount)
    (fee : t.reserve ≤ s.funds (.hidden t.payer) + a.amount + b.amount - t.send) :
    Run grant (project s) (mainOps s t a b) (project (main s t a b)) := by
  let one := redeem s a.position (a.credit t)
  let two := claimed s t a b
  let business := pay two t (.public t.recipient) t.send
  have fresh : b.position ∉ one.spent := by
    simpa [one,redeem,Ne.symm distinct] using second.2
  have sendFund : t.send ≤ two.funds (.hidden t.payer) := by simpa [two] using send
  have feeFund : t.reserve ≤ business.funds (.hidden t.payer) := by
    rwa [show business = pay two t (.public t.recipient) t.send by rfl,
      pay_payer _ _ _ _ (by simp),show two = claimed s t a b by rfl,claimed_payer]
  unfold main mainOps
  rw [PublicationInventory.project_addGaps]
  exact .cons (PublicationInventory.settle_claim first.1 first.2)
    (.cons (PublicationInventory.settle_claim (s := one) (c := b.credit t) second.1 fresh)
      (.cons (PublicationInventory.settle_promote (c := ⟨.hidden t.payer,.public t.recipient,t.send⟩) authorized (debit_split two _ _ sendFund))
        (.cons (PublicationInventory.settle_promote (c := ⟨.hidden t.payer,.feeInbox,t.reserve⟩) authorized (debit_split business _ _ feeFund)) .nil)))

theorem fallback_run (grant : Holding Nat → Prop) (s : State Nat) (t : Terms)
    (authorized : grant (.hidden t.payer)) (fee : t.reserve ≤ s.funds (.hidden t.payer)) :
    Run grant (project s) (fallbackOps t) (project (fallback s t)) := by
  unfold fallback fallbackOps
  rw [PublicationInventory.project_addGaps]
  exact .cons (PublicationInventory.settle_promote (c := ⟨.hidden t.payer,.feeInbox,t.reserve⟩) authorized (debit_split s _ _ fee)) .nil

end LEE.Settlement.PrivateValue
