import ResourceLedgerHistory
import ComponentAuthentication

/-! Signer authentication on the same-head ledger. `check_nonces` and
`authenticate_signers` (`validated_state_diff/mod.rs:689–731,811–822`) refuse a
transaction as invalid input, uncharged and without effect, unless each distinct
signer presents its current nonce and key. The diff's signer rows are derived from
the authenticated claims. The resource view forgets nonces and keys, so the ideal
keeps the registry beside it behind the same guard. -/
set_option autoImplicit false
namespace LEE.V041.SignedLedger
open LEE.Component
open PreparedLedger (Context Attempt Receipt)
open SettlementAtomicity (Ledger PublicAccount Applied SelectionFor)
open ResourceLedgerBridge (view Admission SameAdmission)

abbrev Claim := Authentication.Claim Nat Nat

def registry (s : Ledger) : Authentication.Registry Nat Nat := fun a =>
  (((s.accounts a).getD {}).nonce,((s.accounts a).getD {}).key)

def rows (claims : List Claim) : List (Nat × Nat) := claims.map fun c => (c.signer,c.next)

def sign {g : ReplaySettlement.Guest} (a : Attempt g) (claims : List Claim) : Attempt g :=
  {a with envelope := {a.envelope with signers := rows claims}}

def refusal : Receipt := .rejected (.structural 1)

def committed : Receipt → Bool
  | .rejected _ => false
  | _ => true

def release (c : Context) : Open (List Claim × Attempt c.guest) Receipt Empty Ledger := fun s x =>
  if Authentication.valid (registry s) x.1 then PreparedLedger.release c s (sign x.2 x.1)
  else Part.some (.ok (refusal,s))

def ideal (c : Context) (admit : Admission) :
    Open (List Claim × Attempt c.guest) Receipt Empty
      (Authentication.Registry Nat Nat × ResourceLedgerBridge.State) :=
  Authentication.guarded refusal committed fun cs s a => ResourceLedgerBridge.ideal c admit s (sign a cs)

private def entry (v : Option PublicAccount) : Nat × Nat := ((v.getD {}).nonce,(v.getD {}).key)

private def Keeps (s : Ledger) (writes : List (Nat × PublicAccount)) : Prop :=
  ∀ w ∈ writes, (w.2.nonce,w.2.key) = registry s w.1

private theorem keeps_lookup {s : Ledger} {writes} (keeps : Keeps s writes) (a : Nat) :
    entry ((writes.lookup a).orElse fun _ => s.accounts a) = registry s a := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨b,v⟩ := w
    by_cases eq : a = b
    · subst eq
      simpa [List.lookup,entry] using keeps (a,v) List.mem_cons_self
    · simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using
        ih fun w mem => keeps w (List.mem_cons_of_mem _ mem)

private theorem keeps_net {s : Ledger} {writes} (keeps : Keeps s writes) :
    Keeps s (SettlementAtomicity.netWrites s writes) := by
  induction writes with
  | nil => exact keeps
  | cons w rest ih =>
    have tail := ih fun w mem => keeps w (List.mem_cons_of_mem _ mem)
    simp only [SettlementAtomicity.netWrites]
    split
    · exact fun w mem => tail w (List.mem_filter.mp mem).1
    · intro v mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keeps _ List.mem_cons_self
      · exact tail v (List.mem_filter.mp mem).1

private theorem execute_keeps {s : Ledger} {st : SettlementAtomicity.Stage} (keeps : Keeps s st.writes) (calls) :
    Keeps s (SettlementAtomicity.execute s st calls).1.writes := by
  induction calls generalizing st with
  | nil => exact keeps
  | cons call rest ih =>
    simp only [SettlementAtomicity.execute]
    split
    · exact keeps
    · apply ih
      intro w mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keeps_lookup keeps call.address
      · exact keeps w mem

private theorem trial_keeps {s : Ledger} {work bindings published st}
    (ok : SettlementAtomicity.trial s work bindings published = .ok st) : Keeps s st.writes := by
  unfold SettlementAtomicity.trial at ok
  split at ok
  · cases ok
  · rename_i staged run
    split at ok
    · cases ok
    · cases ok
      simpa [run] using execute_keeps (s := s) (st := {}) (fun _ none => by cases none) work

private theorem result_keeps {program g} {s : Ledger} {tx raw st}
    (ok : ReplaySettlement.trialResult program g s tx raw = .ok st) : Keeps s st.writes := by
  cases raw with
  | error => cases ok
  | ok pub =>
    simp only [ReplaySettlement.trialResult] at ok
    split at ok
    · cases ok
      intro w mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl
    · cases ok

/-- Every diff the release can select carries the transaction's signer rows, and
its writes keep each account's nonce and key at the validation head. -/
private theorem selected {s : Ledger} {replay tx result chosen} (sel : SelectionFor s replay tx result chosen)
    (staged : ∀ st, result = .ok st → Keeps s st.writes) :
    ∀ d, chosen.value? = some d → d.signers = tx.signers ∧ Keeps s d.writes := by
  intro d picked
  cases sel with
  | admission | structural | unfunded | failedFallback => cases picked
  | main _ ok => cases picked; exact ⟨rfl,keeps_net (staged _ ok)⟩
  | external => cases picked; exact ⟨rfl,fun _ none => by cases none⟩
  | fallback _ _ _ _ trial =>
    cases picked
    refine ⟨rfl,keeps_net ?_⟩
    unfold SettlementAtomicity.fallbackTrial at trial
    split at trial
    · cases trial
    · exact trial_keeps trial

private def rotated (a : Nat) (old : Option PublicAccount) (row : Nat × Nat) : Option PublicAccount :=
  if a = row.1 then some {old.getD {} with nonce := (old.getD {}).nonce + 1,key := row.2} else old

private theorem fold_rows (a : Nat) (claims : List Claim) (old : Option PublicAccount) :
    entry ((rows claims).foldl (rotated a) old) =
      claims.foldl (fun x c => if a = c.signer then (x.1 + 1,c.next) else x) (entry old) := by
  induction claims generalizing old with
  | nil => rfl
  | cons c rest ih =>
    simp only [rows,List.map_cons,List.foldl_cons] at ih ⊢
    rw [ih]
    congr 1
    by_cases here : a = c.signer <;> simp [rotated,entry,here]

private theorem registry_applied {root} {s : Ledger} {d f xs} (applied : Applied root s d f xs)
    {claims : List Claim} (signed : d.signers = rows claims) (keeps : Keeps s d.writes) :
    registry f = Authentication.advance (registry s) claims := by
  funext a
  change entry (f.accounts a) = _
  rw [applied.accounts a]
  change entry (d.signers.foldl (rotated a) ((d.writes.lookup a).orElse fun _ => s.accounts a)) = _
  rw [signed,fold_rows,keeps_lookup keeps]
  rfl

/-- A release step on a signed attempt advances exactly the claimed signers when it
commits, through the main diff, the externally funded revert or the proof-funded fee
revert, and leaves every nonce and key unchanged otherwise. -/
theorem registry_after {c : Context} {s : Ledger} {a : Attempt c.guest} {claims : List Claim} {o t}
    (ran : .ok (o,t) ∈ PreparedLedger.release c s (sign a claims)) :
    registry t = if committed o then Authentication.advance (registry s) claims else registry s := by
  obtain ⟨out,settled,eq⟩ := (Part.mem_map_iff _).mp ran
  simp only [Except.ok.injEq] at eq
  rcases (ReplaySettlement.prepared_settle_iff (sign a claims).valid).mp settled with
    ⟨e,_,rfl⟩ | ⟨_,raw,chosen,_,sel,app⟩
  · cases eq; rfl
  · have pick := selected sel fun _ => result_keeps
    cases app with
    | rejected | mainRejected | revertRejected => cases eq; rfl
    | main applied | reverted applied =>
      cases eq
      obtain ⟨signed,keeps⟩ := pick _ rfl
      exact registry_applied applied signed keeps

/-- Up to its registry, the signed release is the authentication guard around the
same-head release of the signed attempt. No admission premise is needed. -/
theorem registry_commutes (c : Context) :
    Commutes (fun s => (registry s,s)) (release c)
      (Authentication.guarded refusal committed fun cs s a => PreparedLedger.release c s (sign a cs)) := by
  rintro s ⟨cs,a⟩
  by_cases ok : Authentication.valid (registry s) cs = true
  · simp only [release,Authentication.guarded,ok,if_true]
    have support {p : Part (Except Empty (Receipt × Ledger))}
        {f g : _ → Except Empty (Receipt × Authentication.Registry Nat Nat × Ledger)}
        (same : ∀ r ∈ p, f r = g r) : p.map f = p.map g :=
      Part.ext' Iff.rfl fun d _ => same _ (Part.get_mem (o := p) d)
    apply support
    rintro (e | ⟨o,t⟩) ran
    · exact e.elim
    · simp only [Except.map,mapState,Prod.map,id_eq,registry_after ran]
  · simp only [release,Authentication.guarded,ok,Bool.false_eq_true,if_false]
    rfl

/-- The residual premise covers only the admission policy outside the signer check. -/
theorem signed_commutes (c : Context) (admit : Admission) (same : SameAdmission c admit) :
    Commutes (fun s => (registry s,view s)) (release c) (ideal c admit) := by
  intro s x
  have viewed := Authentication.guarded_commutes (refuse := refusal) (commits := committed) (f := view)
    (p := fun cs s a => PreparedLedger.release c s (sign a cs))
    (p' := fun cs s a => ResourceLedgerBridge.ideal c admit s (sign a cs))
    (fun cs t a => ResourceLedgerBridge.ledger_commutes c admit same t (sign a cs)) (registry s,s) x
  rw [registry_commutes c s x,Part.map_map] at viewed
  exact viewed.trans (congrArg (Part.map · _) (funext fun r => by cases r <;> rfl))

theorem signed_history (c : Context) (admit : Admission) (same : SameAdmission c admit) (s : Ledger)
    (inputs : List (List Claim × Attempt c.guest)) :
    history (ideal c admit) (registry s,view s) inputs =
      (history (release c) s inputs).map (mapState fun s => (registry s,view s)) :=
  (signed_commutes c admit same).history s inputs

/-- A nonempty claim list is accepted, as main or revert, at most once in any
release history, whatever the admission policy. -/
theorem accepted_once (c : Context) {claims : List Claim} (nonempty : claims ≠ []) {s t : Ledger}
    {inputs : List (List Claim × Attempt c.guest)} {receipts : List Receipt}
    (ran : .ok (receipts,t) ∈ history (release c) s inputs) :
    (inputs.zip receipts).countP (fun x => decide (x.1.1 = claims) && committed x.2) ≤ 1 := by
  apply Authentication.at_most_once (refuse := refusal) rfl nonempty (q := (registry s,s)) (q' := (registry t,t))
  rw [(registry_commutes c).history s inputs]
  exact Part.mem_map _ ran

/-- The view forgets nonces (`forgets_nonce`). A release admission that accepts an
attempt exactly at one nonce of one signer, as `check_nonces` does, therefore has no
counterpart over the view; the signer check needs the separate guard. -/
theorem no_same_admission (c : Context) (a : Attempt c.guest) (signer nonce : Nat)
    (checks : ∀ s, c.admission s a.preparation a.envelope = none ↔ ((s.accounts signer).getD {}).nonce = nonce) :
    ¬ ∃ admit, SameAdmission c admit := by
  rintro ⟨admit,same⟩
  let s : Ledger := {accounts := fun _ => some {nonce := nonce}}
  let t : Ledger := {accounts := fun _ => some {nonce := nonce + 1}}
  have fresh := (checks s).mpr rfl
  have used : ((t.accounts signer).getD {}).nonce ≠ nonce := by simp [t]
  apply used
  apply (checks t).mp
  rw [← same t a,show view t = view s from rfl,same s a,fresh]

end LEE.V041.SignedLedger
