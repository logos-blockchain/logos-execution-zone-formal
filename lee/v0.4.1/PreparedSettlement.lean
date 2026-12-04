import PreparedSettlementOutput
import IdealReplayAgreementWire
import TaggedPrivateAgreement
import TaggedPublicAgreement
import FlatSplitAgreement

/-! A fixed successful tagged private preparation ties the indexed public machine, the
whole executor, and the chain selector together. All guest success and failure evidence
is computed before publication checks and diff application. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement
open SettlementAtomicity hiding settle
open FlatRefinement (ports side request)

/-- Any live validation head may be tried. The same prediction groups, exact boundary
word and private result must give a whole run at that head. Admission, postchecks and
the independent application head supply the remaining conditions for durable main. -/
theorem prepared_main_iff {program g root pre live feeLimit p env f xs}
    (fixed : p.Valid g) :
    .main (f,xs) ∈ settle program g root pre live feeLimit p env ↔
      env.admission = none ∧ ∃ pub,
        FlatWorkStack.Accepted (erase g) p.receiver p.message p.initial (publicSide pre)
          p.groups p.word p.final pub ∧
        postcheck pre (transaction program g p env) (stage program g pre pub) = none ∧
        Applied root live (mainDiff pre (transaction program g p env) (stage program g pre pub)) f xs := by
  have prepared := Tagged.private_success_iff.mp fixed
  simp_rw [main_iff,Tagged.public_success_iff,FlatSplit.prepared_word_across_heads prepared]

/-- Private preparation authenticates every named private-to-public origin.
At any public head the independent endpoint may therefore be compared directly
with the tagged scanner, for refusals and divergence as well as successes. -/
theorem Preparation.Valid.authentic {g p} (fixed : Preparation.Valid p g) : IdealReplay.Authentic p.word :=
  IdealReplay.authentic_of_publicOrigins (Tagged.private_success_iff.mp fixed).publicOrigins

/-- The private boundary drives the independent public endpoint. On success it
returns the live public cells and chronological receiver/pre-state pairs.
Its first failure is an observed endpoint response. -/
def PreparedAttempt (g : Guest) (pre : Ledger) (p : Preparation)
    (raw : Except Tagged.Error WorkStack.Side) : Prop :=
  IdealReplay.tagResult raw ∈ IdealReplay.independent (erase g) (publicSide pre) p.word

theorem attempt_iff {g pre p raw} (fixed : p.Valid g) :
    raw ∈ Tagged.publicRun (erase g) (publicSide pre) p.word ↔ PreparedAttempt g pre p raw :=
  IdealReplay.tagged_iff_independent fixed.authentic

theorem prepared_undefined_iff {g pre} {p : Preparation} (fixed : p.Valid g) :
    Tagged.publicRun (erase g) (publicSide pre) p.word = Part.none ↔
      IdealReplay.endpoint (erase g) (publicSide pre) p.word = Part.none :=
  IdealReplay.undefined_iff fixed.authentic

private theorem completed_iff {program g root pre live feeLimit p env raw out}
    (admit : env.admission = none) :
    finish program g root pre live feeLimit (transaction program g p env) raw = out ↔
      ∃ chosen, SelectionFor pre (nativeCredit feeLimit) (transaction program g p env)
        (trialResult program g pre (transaction program g p env) raw) chosen ∧
        Application root live chosen out := by
  let tx := transaction program g p env
  let result := trialResult program g pre tx raw
  have sel : selectResult pre (nativeCredit feeLimit) tx result =
    selectTrial pre (nativeCredit feeLimit) tx result := by simp [selectResult,tx,transaction,admit]
  unfold finish
  constructor
  · intro eq
    exact ⟨_,selectResult_iff.mp sel,application_iff.mp eq⟩
  · rintro ⟨chosen,selected,applied⟩
    have eq := selectResult_iff.mpr selected
    rw [← sel,eq]
    exact application_iff.mpr applied

/-- Complete outcome graph, without a termination premise. Admission can reject before
replay. Otherwise the independent endpoint supplies the
first error or successful final public state and log. The selection receipt specifies every field of the main,
proof-fee or external-signer diff, including fallback failure priority. Application may
also reject that selected diff at its own head, preserving that head and emitting nothing. -/
theorem prepared_settle_iff {program g root pre live feeLimit p env out}
    (fixed : p.Valid g) :
    out ∈ settle program g root pre live feeLimit p env ↔
      (∃ e, env.admission = some e ∧ out = .rejected e) ∨
      (env.admission = none ∧ ∃ raw chosen, PreparedAttempt g pre p raw ∧
        SelectionFor pre (nativeCredit feeLimit) (transaction program g p env)
          (trialResult program g pre (transaction program g p env) raw) chosen ∧
        Application root live chosen out) := by
  cases admit : env.admission with
  | some e => simp [settle,admit]
  | none =>
    simp only [settle,admit,Part.mem_map_iff,reduceCtorEq,false_and,exists_false,false_or,true_and]
    constructor
    · rintro ⟨raw,run,eq⟩
      obtain ⟨chosen,selected,applied⟩ := (completed_iff admit).mp eq
      exact ⟨raw,chosen,(attempt_iff fixed).mp run,selected,applied⟩
    · rintro ⟨raw,chosen,run,selected,applied⟩
      exact ⟨raw,(attempt_iff fixed).mpr run,(completed_iff admit).mpr ⟨chosen,selected,applied⟩⟩

/-- With the other gates satisfied at their respective heads, existence of a main
settlement is determined solely by whole execution of the frozen word and groups. -/
theorem main_exists_iff_prepared_word {program g root pre live feeLimit p env}
    (fixed : p.Valid g) (admit : env.admission = none)
    (gates : ∀ pub, FlatWorkStack.Accepted (erase g) p.receiver p.message p.initial (publicSide pre)
      p.groups p.word p.final pub →
      postcheck pre (transaction program g p env) (stage program g pre pub) = none ∧
      preflight live (mainDiff pre (transaction program g p env) (stage program g pre pub)) = none) :
    (∃ final xs, .main (final,xs) ∈ settle program g root pre live feeLimit p env) ↔
      ∃ pub, FlatWorkStack.Accepted (erase g) p.receiver p.message p.initial
        (publicSide pre) p.groups p.word p.final pub := by
  constructor
  · rintro ⟨_,_,settled⟩
    obtain ⟨_,pub,run,_,_⟩ := (prepared_main_iff fixed).mp settled
    exact ⟨pub,run⟩
  · rintro ⟨pub,run⟩
    obtain ⟨bound,check⟩ := gates pub run
    cases applied : applyDiff root live (mainDiff pre (transaction program g p env) (stage program g pre pub)) with
    | error e => rw [apply_error_iff.mp applied] at check; contradiction
    | ok o =>
      obtain ⟨f,xs⟩ := o
      exact ⟨f,xs,(prepared_main_iff fixed).mpr ⟨admit,pub,run,bound,apply_ok_iff.mp applied⟩⟩

/-- The real selected and applied result determines an ideal whole trace, with stored
publication indexes and exactly the event list that made it to the public receipt. -/
theorem prepared_main_output {program g root pre live feeLimit p env f xs}
    (fixed : p.Valid g)
    (main : .main (f,xs) ∈ settle program g root pre live feeLimit p env) :
    ∃ pub es, .ok (⟨ports p.word,es⟩,Refinement.cells p.final pub) ∈
        Component.Whole.execute side (FlatRefinement.program (erase g))
          (Refinement.cells p.initial (publicSide pre)) (request p.receiver p.message) ∧
      xs = (wholeEffects program g es).events ∧
      f.publications = live.publications ++ (((wholeEffects program g es).publications.zipIdx
        (live.leaves.length + env.notes.length)).map fun (publication,i) => (i,publication)) := by
  obtain ⟨_,pub,run,_,applied⟩ := (prepared_main_iff fixed).mp main
  exact ⟨pub,applied_whole_output run applied⟩

end LEE.V041.ReplaySettlement
