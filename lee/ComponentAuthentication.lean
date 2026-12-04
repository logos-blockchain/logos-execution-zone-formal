import ComponentHistory

/-! # Signer authentication around a ledger component

A claim presents a signer's nonce and current key and names its next key. The
guard refuses, without running the ledger, unless the signers are distinct and
every claim matches the registry. A committing output advances each signer. -/
set_option autoImplicit false
namespace LEE.Component.Authentication

structure Claim (Addr Key : Type) where
  signer : Addr
  nonce : Nat
  current : Key
  next : Key
  deriving DecidableEq

abbrev Registry (Addr Key : Type) := Addr → Nat × Key

variable {Addr Key : Type} [DecidableEq Addr]

def advance (r : Registry Addr Key) (cs : List (Claim Addr Key)) : Registry Addr Key := fun a =>
  cs.foldl (fun x c => if a = c.signer then (x.1 + 1,c.next) else x) (r a)

private theorem fold_mono (a : Addr) (cs : List (Claim Addr Key)) (x : Nat × Key) :
    x.1 ≤ (cs.foldl (fun x c => if a = c.signer then (x.1 + 1,c.next) else x) x).1 := by
  induction cs generalizing x with
  | nil => exact le_rfl
  | cons c cs ih =>
    refine le_trans ?_ (ih _)
    dsimp only
    split <;> simp

private theorem fold_grows {a : Addr} {cs : List (Claim Addr Key)} {c : Claim Addr Key} (mem : c ∈ cs)
    (here : a = c.signer) (x : Nat × Key) :
    x.1 < (cs.foldl (fun x c => if a = c.signer then (x.1 + 1,c.next) else x) x).1 := by
  induction cs generalizing x with
  | nil => cases mem
  | cons d cs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact lt_of_lt_of_le (by simp [here]) (fold_mono a cs _)
    · exact lt_of_le_of_lt (by dsimp only; split <;> simp) (ih tail _)

variable [DecidableEq Key] {I O E S : Type}

def valid (r : Registry Addr Key) (cs : List (Claim Addr Key)) : Bool :=
  decide ((cs.map Claim.signer).Nodup ∧ ∀ c ∈ cs, r c.signer = (c.nonce,c.current))

/-- The inner step receives the claims, from which a ledger derives its signer rows. -/
def guarded (refuse : O) (commits : O → Bool) (inner : List (Claim Addr Key) → Open I O E S) :
    Open (List (Claim Addr Key) × I) O E (Registry Addr Key × S) := fun q x =>
  if valid q.1 x.1 then
    (inner x.1 q.2 x.2).map (Except.map fun r => (r.1,if commits r.1 then advance q.1 x.1 else q.1,r.2))
  else Part.some (.ok (refuse,q))

/-- The guard commutes with any change of the guarded component's state representation. -/
theorem guarded_commutes {T : Type} {refuse : O} {commits : O → Bool} {f : S → T}
    {p : List (Claim Addr Key) → Open I O E S} {p' : List (Claim Addr Key) → Open I O E T}
    (hom : ∀ cs, Commutes f (p cs) (p' cs)) :
    Commutes (Prod.map id f) (guarded refuse commits p) (guarded refuse commits p') := by
  intro q x
  by_cases ok : valid q.1 x.1 = true
  · simp only [guarded,Prod.map_fst,Prod.map_snd,id_eq,ok,if_true]
    rw [hom x.1 q.2 x.2,Part.map_map,Part.map_map]
    congr 1
    funext r
    cases r <;> rfl
  · simp only [guarded,Prod.map_fst,Prod.map_snd,id_eq,ok,if_false]
    rfl

variable {refuse : O} {commits : O → Bool} {inner : List (Claim Addr Key) → Open I O E S}

private theorem step_registry {q x o q'} (ran : .ok (o,q') ∈ guarded refuse commits inner q x) :
    q'.1 = (if valid q.1 x.1 && commits o then advance q.1 x.1 else q.1) ∧
      (valid q.1 x.1 = false → o = refuse) := by
  unfold guarded at ran
  cases ok : valid q.1 x.1 with
  | false =>
    simp only [ok,Bool.false_eq_true,if_false,Part.mem_some_iff,Except.ok.injEq,Prod.mk.injEq] at ran
    obtain ⟨rfl,rfl⟩ := ran
    simp
  | true =>
    simp only [ok,if_true,Part.mem_map_iff] at ran
    obtain ⟨r,_,eq⟩ := ran
    cases r with
    | error => cases eq
    | ok r =>
      simp only [Except.map,Except.ok.injEq,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      simp

private theorem step_mono {q x o q'} (ran : .ok (o,q') ∈ guarded refuse commits inner q x) (a : Addr) :
    (q.1 a).1 ≤ (q'.1 a).1 := by
  rw [(step_registry ran).1]
  split
  · exact fold_mono a x.1 (q.1 a)
  · exact le_rfl

/-- Nonces never decrease along a finite history. -/
theorem nonce_monotone {q q' : Registry Addr Key × S} {inputs outputs}
    (ran : .ok (outputs,q') ∈ history (guarded refuse commits inner) q inputs) (a : Addr) :
    (q.1 a).1 ≤ (q'.1 a).1 :=
  history_invariant (fun t => (q.1 a).1 ≤ (t.1 a).1)
    (fun before step => le_trans before (step_mono step a)) le_rfl ran

private theorem stale {r : Registry Addr Key} {cs : List (Claim Addr Key)} {c} (mem : c ∈ cs)
    (used : c.nonce < (r c.signer).1) : valid r cs = false := by
  simp only [valid,decide_eq_false_iff_not,not_and]
  intro _ all
  rw [all c mem] at used
  exact lt_irrefl _ used

private theorem spent (refused : commits refuse = false) {cs : List (Claim Addr Key)} {c} (mem : c ∈ cs)
    {q q' : Registry Addr Key × S} {i o} (step : .ok (o,q') ∈ guarded refuse commits inner q (cs,i))
    (committed : commits o = true) : c.nonce < (q'.1 c.signer).1 := by
  obtain ⟨moved,refusal⟩ := step_registry step
  cases ok : valid q.1 cs with
  | false => rw [refusal ok,refused] at committed; cases committed
  | true =>
    have current := (decide_eq_true_iff.mp ok).2 c mem
    rw [moved]
    simp only [ok,committed,Bool.and_self,if_true]
    calc c.nonce = (q.1 c.signer).1 := by rw [current]
      _ < _ := fold_grows mem rfl (q.1 c.signer)

/-- Replay law: once a nonempty claim list commits, every state reached afterwards
refuses it again, leaving that state unchanged. -/
theorem replay_refused (refused : commits refuse = false) {cs : List (Claim Addr Key)} (nonempty : cs ≠ [])
    {q q' : Registry Addr Key × S} {i o} (step : .ok (o,q') ∈ guarded refuse commits inner q (cs,i))
    (committed : commits o = true) {inputs outputs} {q'' : Registry Addr Key × S}
    (later : .ok (outputs,q'') ∈ history (guarded refuse commits inner) q' inputs) (j : I) :
    guarded refuse commits inner q'' (cs,j) = Part.some (.ok (refuse,q'')) := by
  obtain ⟨c,mem⟩ := List.exists_mem_of_ne_nil cs nonempty
  have invalid := stale mem (lt_of_lt_of_le (spent refused mem step committed) (nonce_monotone later c.signer))
  simp [guarded,invalid]

private theorem never (refused : commits refuse = false) {cs : List (Claim Addr Key)} {c} (mem : c ∈ cs)
    {q q' : Registry Addr Key × S} {inputs outputs} (used : c.nonce < (q.1 c.signer).1)
    (ran : .ok (outputs,q') ∈ history (guarded refuse commits inner) q inputs) :
    (inputs.zip outputs).countP (fun x => decide (x.1.1 = cs) && commits x.2) = 0 := by
  induction inputs generalizing q outputs with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨o,u,tail,step,more,rfl⟩ := history_cons.mp ran
    rw [List.zip_cons_cons,List.countP_cons,ih (lt_of_lt_of_le used (step_mono step c.signer)) more]
    by_cases hit : x.1 = cs
    · subst hit
      simp [(step_registry step).2 (stale mem used),refused]
    · simp [hit]

/-- In a finite history, at most one input carrying a fixed nonempty claim list
has a committing output. -/
theorem at_most_once (refused : commits refuse = false) {cs : List (Claim Addr Key)} (nonempty : cs ≠ [])
    {q q' : Registry Addr Key × S} {inputs outputs}
    (ran : .ok (outputs,q') ∈ history (guarded refuse commits inner) q inputs) :
    (inputs.zip outputs).countP (fun x => decide (x.1.1 = cs) && commits x.2) ≤ 1 := by
  obtain ⟨c,mem⟩ := List.exists_mem_of_ne_nil cs nonempty
  induction inputs generalizing q outputs with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨o,u,tail,step,more,rfl⟩ := history_cons.mp ran
    obtain ⟨claims,i⟩ := x
    rw [List.zip_cons_cons,List.countP_cons]
    by_cases hit : claims = cs ∧ commits o = true
    · obtain ⟨rfl,committed⟩ := hit
      rw [never refused mem (spent refused mem step committed) more]
      simp [committed]
    · have skipped : (decide ((claims,i).1 = cs) && commits o) = false := by
        simpa using hit
      rw [skipped]
      simpa using ih more

end LEE.Component.Authentication
