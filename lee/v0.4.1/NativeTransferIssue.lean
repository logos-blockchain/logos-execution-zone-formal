import NativeCreditWire
import NativeLedgerBalance
import PublicationIdentity

/-! Public issuance of a native credit to a canonical private destination.
The effective grants come from the executor. This is the unpromoted public
handler and its one clear publication, on the admitted main branch.
Unsuccessful typed native responses share the symbolic chargeable error.
-/
set_option autoImplicit false
namespace LEE.V041.NativeTransferIssue
open SettlementAtomicity NativeCreditWire
open SettlementNativeFee (publicBalance)

def publication (src dst : Nat) (n : Amount) : Publication :=
  ⟨body src dst n.val,none⟩

def invocation (src dst : Nat) (ctx : Actor.Context) (n : Amount) : Invocation :=
  ⟨src,fun account =>
    match issueResponse src dst ctx n account.data with
    | none => .error (.chargeable 0)
    | some (post,p) => .ok {data := post,published := [p]}⟩

def transaction (signers : List (Nat × Nat)) (src dst : Nat) (ctx : Actor.Context) (n : Amount) : Tx :=
  {signers := signers,main := [invocation src dst ctx n],externalFee := true}

private def updated (pre : SettlementAtomicity.Ledger) (src : Nat) (n : Amount) : PublicAccount :=
  {((pre.accounts src).getD {}) with data := publicBalance pre src - n.val}

private def stage (pre : SettlementAtomicity.Ledger) (src dst : Nat) (n : Amount) : Stage :=
  {writes := [(src,updated pre src n)], published := [publication src dst n]}

def issuedDiff (pre : SettlementAtomicity.Ledger) (signers : List (Nat × Nat)) (src dst : Nat) (n : Amount) : Diff :=
  {signers := signers,writes := netWrites pre [(src,updated pre src n)],published := [publication src dst n]}

private theorem trial_iff {pre signers src dst ctx n st} :
    mainTrial pre (transaction signers src dst ctx n) = .ok st ↔
      Actor.nativeId src ∈ ctx.grants ∧ n.val ≤ publicBalance pre src ∧
      publicBalance pre src ≤ limit ∧ (pre.bindings dst).isSome = true ∧ st = stage pre src dst n := by
  cases result : issueResponse src dst ctx n (publicBalance pre src) with
  | none =>
    have impossible (a : Actor.nativeId src ∈ ctx.grants) (b : n.val ≤ publicBalance pre src)
        (bounded : publicBalance pre src ≤ limit) : False := by
      have yes := (issue_iff (destination := dst)).mpr ⟨a,b,bounded,rfl⟩
      rw [result] at yes
      contradiction
    simp [publicBalance] at result
    simp [mainTrial,transaction,trial,execute,invocation,result]
    exact fun a b bounded => False.elim (impossible a b bounded)
  | some pair =>
    obtain ⟨auth,funded,bounded,rfl⟩ := issue_iff.mp result
    simp only [publicBalance] at result
    have sufficient : n.val ≤ ((pre.accounts src).getD {}).data := funded
    have canonical : ((pre.accounts src).getD {}).data ≤ limit := bounded
    cases registered : pre.bindings dst <;>
      simp [mainTrial,transaction,trial,execute,invocation,result,auth,funded,unsupported,
        unboundAddress,publication,body,registered,stage,updated,publicBalance,sufficient,canonical,eq_comm]

/-- Every accepted main transaction in this fragment has an actual funded
debit and a registered recovery binding. The post-state is fixed by the
tag's application of the independently constructed publication and write. -/
theorem accepted_iff {r pre live replay signers src dst ctx n final events} :
    settle r pre live replay (transaction signers src dst ctx n) = .main (final,events) ↔
      Actor.nativeId src ∈ ctx.grants ∧ n.val ≤ publicBalance pre src ∧
      publicBalance pre src ≤ limit ∧ (pre.bindings dst).isSome = true ∧
      Applied r live (issuedDiff pre signers src dst n) final events := by
  rw [settle_iff]
  constructor
  · rintro ⟨chosen,selected,applied⟩
    cases applied with
    | main facts =>
      cases selected with
      | main _ ran =>
        obtain ⟨auth,funded,canonical,bound,rfl⟩ := trial_iff.mp ran
        exact ⟨auth,funded,canonical,bound,facts⟩
  · rintro ⟨auth,funded,canonical,bound,facts⟩
    exact ⟨_,.main rfl (trial_iff.mpr ⟨auth,funded,canonical,bound,rfl⟩),.main facts⟩

/-- Holds also when a zero transfer omits an existing unchanged write and
when an overlapping signer rotates its key. The amounts use one common head. -/
theorem public_after {r pre signers src dst n final events}
    (applied : Applied r pre (issuedDiff pre signers src dst n) final events) (a : Nat) :
    publicBalance final a = if a = src then publicBalance pre src - n.val else publicBalance pre a := by
  rw [SettlementNativeFee.balance_after applied]
  simp only [issuedDiff,netWrites_lookup]
  by_cases same : a = src
  · subst a
    simp only [List.lookup_cons_self,if_true]
    by_cases unchanged : pre.accounts src = some (updated pre src n)
    · rw [if_pos unchanged]
      exact congrArg (fun account : Option PublicAccount => (account.getD {}).data) unchanged
    · rw [if_neg unchanged]
      rfl
  · simp [List.lookup,beq_eq_false_iff_ne.mpr same,same,publicBalance]

end LEE.V041.NativeTransferIssue
