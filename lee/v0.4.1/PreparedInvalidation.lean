import ComponentInvalidation
import PreparedSettlement
import FlatFootprint
import ReplaySettlementFees
import PreparedReplayCharge

/-! Conditions on candidate public heads for a fixed private preparation. Success is
a backwards predicate on the actual local bursts requested by its wire. A first
failure has a finite consumed-prefix certificate. Divergence means that every
reachable prefix has a continuation. None of these predicates calls tagged replay. -/
set_option autoImplicit false
namespace LEE.V041.PreparedInvalidation
open WorkStack (Actor Call Handler Side Token)
open ReplaySettlement (Guest Preparation erase publicSide)
open FlatRefinement (side ports program localState logEntry)
open IdealReplay (EndpointCursor EndpointResult)
open Component

/-- A public turn must emit its prescribed port and leave a successor satisfying
the suffix. At the end the public call stack must be empty. The postcondition
can inspect any part of the public successor, including its appended input log. -/
def accepts (h : Handler) (w : List Token) (s : Side) (post : Side → Prop) : Prop :=
  Invalidation.requirements true (sessionEndpoints side (program h) true)
    (fun es u => ∃ pub, u = localState true pub ∧ pub.inputs = s.inputs ++ es.map logEntry ∧ post pub)
    (ports w) none (localState true s)

theorem success_iff {g p} (fixed : Preparation.Valid p g) (s : Side) (post : Side → Prop) :
    (∃ pub, .ok pub ∈ Tagged.publicRun (erase g) s p.word ∧ post pub) ↔
      accepts (erase g) p.word s post := by
  unfold accepts
  rw [Invalidation.requirements_iff]
  have origins := (Tagged.private_success_iff.mp fixed).publicOrigins
  simp_rw [Tagged.public_success_iff,FlatSplit.replay_iff_sideAccepts origins]
  constructor
  · rintro ⟨pub,⟨chunks,play,log⟩,goal⟩
    exact ⟨chunks,_,play,pub,rfl,log,goal⟩
  · rintro ⟨chunks,_,play,pub,rfl,log,goal⟩
    exact ⟨pub,⟨chunks,play,log⟩,goal⟩

private abbrev tick (h : Handler) : EndpointCursor → EndpointResult ⊕ EndpointCursor := WireAttempt.step side (fun a => program h a.val)
private abbrev start (s : Side) (w : List Token) := WireAttempt.start (O := Nat) side
  (localState true s).cells (ports w)

def reachable (h : Handler) (s : Side) (w : List Token) (q : EndpointCursor) : Prop :=
  Relation.ReflTransGen (fun u v => tick h u = .inr v) (start s w) q

/-- The rejecting step is reachable through continuing transitions only. Its offset
is the consumed prefix length, and its remaining wire still begins with the
unconsumed offending item when such an item exists. -/
def firstFault (h : Handler) (s : Side) (w : List Token) (reason : Tagged.Error) : Prop :=
  ∃ used, ∃ q : EndpointCursor, ∃ d : WireAttempt.Diagnostic Actor Unit, ports w = used ++ q.remaining ∧
    d.offset = used.length ∧ reachable h s w q ∧ tick h q = .inl (.error d) ∧
    IdealReplay.diagnostic d = .inl reason

private theorem extend {h : Handler} {q q' : EndpointCursor} {out : EndpointResult}
    (path : Relation.ReflTransGen (fun u v => tick h u = .inr v) q q')
    (tail : WireAttempt.Run side (fun a => program h a.val) q' out) :
    WireAttempt.Run side (fun a => program h a.val) q out := by
  induction path with
  | refl => exact tail
  | tail _ advance ih => exact ih (.next advance tail)

theorem failure_iff {g p} (fixed : Preparation.Valid p g) (s : Side) (err : Tagged.Error) :
    .error err ∈ Tagged.publicRun (erase g) s p.word ↔ firstFault (erase g) s p.word err := by
  rw [IdealReplay.first_error_iff fixed.authentic]
  constructor
  · rintro ⟨d,ran,report⟩
    obtain ⟨used,q,word,index,path,last⟩ := WireAttempt.fault_at_prefix side _ _ _ ran
    exact ⟨used,q,d,word,index,path,last,report⟩
  · rintro ⟨_,_,d,_,_,path,last,report⟩
    exact ⟨d,(WireAttempt.mem_run_iff ..).mpr (extend path (.stop last)),report⟩

def continues (h : Handler) (s : Side) (w : List Token) : Prop :=
  ∀ q, reachable h s w q → ∃ next, tick h q = .inr next

theorem divergence_iff {g p} (fixed : Preparation.Valid p g) (s : Side) :
    Tagged.publicRun (erase g) s p.word = Part.none ↔ continues (erase g) s p.word := by
  rw [IdealReplay.undefined_iff fixed.authentic]
  constructor
  · intro empty q path
    cases move : tick (erase g) q with
    | inr next => exact ⟨next,rfl⟩
    | inl out =>
      have finished : out ∈ IdealReplay.endpoint (erase g) s p.word :=
        (WireAttempt.mem_run_iff ..).mpr (extend path (.stop move))
      rw [empty] at finished
      exact (Part.not_mem_none _ finished).elim
  · intro more
    apply WireAttempt.undefined_of_invariant (P := reachable (erase g) s p.word)
    · intro q path
      obtain ⟨next,go⟩ := more q path
      exact ⟨next,go,path.tail go⟩
    · exact .refl

inductive Class where
  | success
  | failure (reason : Tagged.Error)
  | divergent

def classified (h : Handler) (s : Side) (w : List Token) : Class → Prop
  | .success => ∃ pub, .ok pub ∈ Tagged.publicRun h s w
  | .failure e => .error e ∈ Tagged.publicRun h s w
  | .divergent => Tagged.publicRun h s w = Part.none

/-- Exact set of live heads with the same replay class as a reference head.
Success disregards the resulting public data and log; the failure comparison retains
the tagged first error, including the index of either kind of boundary mismatch. -/
theorem same_class_iff {g p} (fixed : Preparation.Valid p g) (old live : Side) :
    (∃ c, classified (erase g) old p.word c ∧ classified (erase g) live p.word c) ↔
      (accepts (erase g) p.word old (fun _ => True) ∧ accepts (erase g) p.word live (fun _ => True)) ∨
      (∃ e, firstFault (erase g) old p.word e ∧ firstFault (erase g) live p.word e) ∨
      (continues (erase g) old p.word ∧ continues (erase g) live p.word) := by
  have success (s : Side) : classified (erase g) s p.word .success ↔
      accepts (erase g) p.word s (fun _ => True) := by simpa [classified] using success_iff fixed s (fun _ => True)
  constructor
  · rintro ⟨c,first,second⟩
    cases c with
    | success => exact .inl ⟨(success _).mp first,(success _).mp second⟩
    | failure e => exact .inr (.inl ⟨e,(failure_iff fixed ..).mp first,(failure_iff fixed ..).mp second⟩)
    | divergent => exact .inr (.inr ⟨(divergence_iff fixed _).mp first,(divergence_iff fixed _).mp second⟩)
  · rintro (⟨a,b⟩ | ⟨e,a,b⟩ | ⟨a,b⟩)
    · exact ⟨.success,(success _).mpr a,(success _).mpr b⟩
    · exact ⟨.failure e,(failure_iff fixed ..).mpr a,(failure_iff fixed ..).mpr b⟩
    · exact ⟨.divergent,(divergence_iff fixed _).mpr a,(divergence_iff fixed _).mpr b⟩

/-- Agreement on the preview's public receiver data suffices even for equality of the
new public log entries and the whole touched-data successor. Prior log prefixes and
untouched live balances may vary independently. -/
theorem footprint_sufficient {g p old preview} (fixed : Preparation.Valid p g)
    (success : .ok preview ∈ Tagged.publicRun (erase g) old p.word) (live : Side)
    (agree : ∀ entry ∈ preview.inputs.drop old.inputs.length,
      old.state entry.1.receiver = live.state entry.1.receiver) :
    accepts (erase g) p.word live (fun pub => pub = FlatSplit.replayResult old preview live) := by
  have whole := FlatSplit.private_root_mode_agreement.mpr
    ⟨Tagged.private_success_iff.mp fixed,Tagged.public_success_iff.mp success⟩
  have run := (FlatSplit.replay_of_unchanged_footprint whole live agree).1
  exact (success_iff fixed ..).mp ⟨_,Tagged.public_success_iff.mpr run,rfl⟩

/-- Main settlement additionally tests admission, validation postchecks and the
chosen diff at the application ledger. These tests concern two explicit heads. -/
theorem settled_main_iff {g p programId root pre live limit env f xs}
    (fixed : Preparation.Valid p g) :
    .main (f,xs) ∈ ReplaySettlement.settle programId g root pre live limit p env ↔
      env.admission = none ∧ accepts (erase g) p.word (publicSide pre) (fun pub =>
        let tx := ReplaySettlement.transaction programId g p env
        let st := ReplaySettlement.stage programId g pre pub
        ReplaySettlement.postcheck pre tx st = none ∧
          SettlementAtomicity.Applied root live (SettlementAtomicity.mainDiff pre tx st) f xs) := by
  rw [ReplaySettlement.main_iff,← success_iff fixed]

/-- Admission and externally funded fees turn an actual first-fault prefix into
a signer-only charged revert, subject to the application check on that effect. -/
theorem settled_external_iff {g p programId root pre live limit env err out}
    (fixed : Preparation.Valid p g) (admitted : env.admission = none)
    (externalFee : env.externalFee = true) (noProof : env.fallback = none)
    (first : firstFault (erase g) (publicSide pre) p.word err) :
    out ∈ ReplaySettlement.settle programId g root pre live limit p env ↔
      SettlementAtomicity.Application root live (.reverted (ReplaySettlement.fault err)
        {signers := env.signers}) out := by
  have bad := (failure_iff fixed ..).mpr first
  exact ReplaySettlement.external_error_iff admitted bad
    (ReplaySettlement.prepared_replay_charged fixed bad) externalFee noProof

end LEE.V041.PreparedInvalidation
