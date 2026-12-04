import PreparedSettlement
import FlatFootprint

/-! Public account data after applying a successful prepared action at the same head on
which it was validated. The guest sees zero for an absent account. A signer may create
that account or rotate its key and nonce, while preserving the projected data. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement
open SettlementAtomicity hiding settle
open WorkStack (Side)
open FlatRefinement (ports side request)

private def receiver (entry : Entry) := entry.1.receiver

private theorem untouched {g head} {p : Preparation} {pub a}
    (accepted : FlatWorkStack.Accepted (erase g) p.receiver p.message p.initial (publicSide head)
      p.groups p.word p.final pub) (absent : a ∉ pub.inputs.map receiver) :
    pub.state a = (publicSide head).state a := by
  have repeatRun := (FlatSplit.replay_of_unchanged_footprint accepted (publicSide head)
    (fun _ _ => rfl)).2
  have same := (FlatWorkStack.Run.unique accepted repeatRun).2.2.1
  have point := congrArg (fun s : Side => s.state a) same
  change pub.state a = (if a ∈ (pub.inputs.drop 0).map receiver then pub.state a else _) at point
  simpa only [List.drop_zero,if_neg absent] using point

/-- Each log entry contributes its receiver and that receiver's final staged account.
This remains true when the same receiver appears several times. -/
private theorem lookup_log (entries : List Entry) (value : Nat → PublicAccount) (a : Nat) :
    (entries.map fun e => (receiver e,value (receiver e))).lookup a =
      if a ∈ entries.map receiver then some (value a) else none := by
  induction entries with
  | nil => simp
  | cons e es ih =>
    by_cases hit : a = receiver e
    · subst a; simp [List.lookup]
    · have same : (a ∈ (e :: es).map receiver) ↔ a ∈ es.map receiver := by
        simp only [List.map_cons,List.mem_cons,hit,false_or]
      have eq := propext same
      simp only [eq]
      simp [List.lookup,hit,ih,beq_eq_false_iff_ne.mpr hit]

private theorem signer_data (signers : List (Nat × Nat)) (a : Nat) (old : Option PublicAccount) :
    ((signers.foldl (fun (v : Option PublicAccount) (signer,key) =>
      if a = signer then some {v.getD {} with nonce := (v.getD {}).nonce + 1,key := key} else v) old).getD {}).data =
      (old.getD {}).data := by
  induction signers generalizing old with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨signer,key⟩ := x
    rw [List.foldl_cons,ih]
    by_cases hit : a = signer <;> simp [hit]

theorem applied_public_data {program g head p env pub root f xs}
    (accepted : FlatWorkStack.Accepted (erase g) p.receiver p.message p.initial (publicSide head)
      p.groups p.word p.final pub)
    (applied : Applied root head (mainDiff head (transaction program g p env) (stage program g head pub)) f xs) :
    (publicSide f).state = pub.state := by
  funext a
  let value (n : Nat) : PublicAccount := {(head.accounts n).getD {} with data := pub.state n}
  let writes := (stage program g head pub).writes
  change ((f.accounts a).getD {}).data = pub.state a
  rw [applied.accounts]
  change ((env.signers.foldl _ ((netWrites head writes).lookup a |>.orElse (fun _ => head.accounts a))).getD {}).data = _
  refine (signer_data env.signers a _).trans ?_
  rw [netWrites_lookup]
  have lookup : writes.lookup a = if a ∈ pub.inputs.map receiver then some (value a) else none := by
    have h := lookup_log pub.inputs.reverse value a
    change (pub.inputs.reverse.map (fun e => (receiver e,value (receiver e)))).lookup a = _
    rw [h]
    simp only [List.map_reverse,List.mem_reverse]
  rw [lookup]
  by_cases visited : a ∈ pub.inputs.map receiver
  · rw [if_pos visited]
    by_cases unchanged : head.accounts a = some (value a)
    · simp only [if_pos unchanged,Option.orElse_none]
      change ((head.accounts a).getD {}).data = pub.state a
      rw [unchanged]; rfl
    · simp only [if_neg unchanged]; rfl
  · simpa only [if_neg visited] using (untouched accepted visited).symm

/-- A common-head main receipt supplies one ideal execution whose actual final public
cells are the data in the applied ledger at every address. The same execution accounts
for the complete receipt and for every publication at its durable position. -/
theorem prepared_main_at_head {program g root head feeLimit p env f xs}
    (fixed : p.Valid g)
    (main : .main (f,xs) ∈ settle program g root head head feeLimit p env) :
    ∃ es, .ok (⟨ports p.word,es⟩,Refinement.cells p.final (publicSide f)) ∈
        Component.Whole.execute side (FlatRefinement.program (erase g))
          (Refinement.cells p.initial (publicSide head)) (request p.receiver p.message) ∧
      xs = (wholeEffects program g es).events ∧
      f.publications = head.publications ++ (((wholeEffects program g es).publications.zipIdx
        (head.leaves.length + env.notes.length)).map fun (publication,i) => (i,publication)) := by
  obtain ⟨_,pub,run,_,applied⟩ := (prepared_main_iff fixed).mp main
  obtain ⟨es,whole,receipt,pubs⟩ := applied_whole_output run applied
  have data := applied_public_data run applied
  have cells : Refinement.cells p.final pub = Refinement.cells p.final (publicSide f) := by
    funext a; cases a with
    | hidden => rfl
    | visible n => exact congrFun data.symm n
  exact ⟨es,cells ▸ whole,receipt,pubs⟩

end LEE.V041.ReplaySettlement
