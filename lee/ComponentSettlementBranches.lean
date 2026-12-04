import ComponentSettlement

/-! Selection and application of a durable receipt from one settlement head. A proof-funded
fallback reads only the original private payer cell and the original public state. Other
private actors cannot be consulted or changed by the fallback. Admission, authorization,
pricing, freshness and final validation are supplied by the settlement being refined. -/
set_option autoImplicit false
namespace LEE.Component.SettlementOutput
open LEE.Settlement (Outcome)

structure Stage (Q Ev Pub Note : Type) where
  cells : Q
  output : Effects Ev Pub
  extraNotes : List Note := []

def stageOf {Q Ev Pub Note : Type} (cells : Q) (visible : Effects (Ev ⊕ Note) Pub) : Stage Q Ev Pub Note :=
  ⟨cells,⟨visible.events.filterMap Sum.getLeft?,visible.publications⟩,visible.events.filterMap Sum.getRight?⟩

/-- Public actor outputs can emit either a receipt event or an extra state note. Private
actor events are discarded by `wholeOutput`; their private proof notes are committed
separately via the admitted journal. -/
def actorStage {A M S Q Ev Pub Note : Type} (side : A → Bool) (pack : S → Q)
    (log : List (Delivery A M × Effects (Ev ⊕ Note) Pub)) (cells : S) : Stage Q Ev Pub Note :=
  stageOf (pack cells) (wholeOutput (fun x => side x.1.target) Prod.snd log)

def wholeTrial {A M Q Ev Pub Note E : Type} {S : A → Type} [DecidableEq A]
    (side : A → Bool) (h : Handlers A M (Effects (Ev ⊕ Note) Pub) E S)
    (pack : Whole.Cells S → Q) (c : Whole.Cells S) (root : Request A M) :
    Part (Except (Failure E) (Stage Q Ev Pub Note)) :=
  (Whole.execute side h c root).map (Except.map fun pair => actorStage side pack pair.1.events pair.2)

theorem wholeTrial_success {A M Q Ev Pub Note E : Type} {S : A → Type} [DecidableEq A]
    {side : A → Bool} {h : Handlers A M (Effects (Ev ⊕ Note) Pub) E S} {pack : Whole.Cells S → Q}
    {c r tr final} (run : .ok (tr,final) ∈ Whole.execute side h c r) :
    .ok (actorStage side pack tr.events final) ∈ wholeTrial side h pack c r :=
  Part.mem_map _ run

theorem wholeTrial_failure {A M Q Ev Pub Note E : Type} {S : A → Type} [DecidableEq A]
    {side : A → Bool} {h : Handlers A M (Effects (Ev ⊕ Note) Pub) E S} {pack : Whole.Cells S → Q}
    {c r e} (run : .error e ∈ Whole.execute side h c r) :
    .error e ∈ wholeTrial side h pack c r := Part.mem_map _ run

/-- A whole actor trial can supply a particular staged receipt exactly when both
separately run sides complete on one word and their own output lists supply that stage.
The external observer never needs private events or a merged activation sequence. -/
theorem wholeTrial_ok_iff_plays {A M Q Ev Pub Note E : Type} {S : A → Type} [DecidableEq A]
    (side : A → Bool) (h : Handlers A M (Effects (Ev ⊕ Note) Pub) E S)
    (pack : Whole.Cells S → Q) (initial : Whole.Cells S) (r : Request A M) (st : Stage Q Ev Pub Note) :
    let b := side r.target
    .ok st ∈ wholeTrial side h pack initial r ↔ ∃ final w mine theirs,
      Plays b (sessionEndpoints side h b) (some (.start r)) (Partition.initial side initial b) w mine
        (Partition.initial side final b) ∧
      Plays (!b) (sessionEndpoints side h (!b)) none (Partition.initial side initial (!b)) w theirs
        (Partition.initial side final (!b)) ∧
      stageOf (pack final) (if b then localOutput Prod.snd mine.flatten theirs.flatten
        else localOutput Prod.snd theirs.flatten mine.flatten) = st := by
  dsimp only
  rw [wholeTrial,Part.mem_map_iff]
  constructor
  · rintro ⟨actual,run,result⟩
    cases actual with
    | error => contradiction
    | ok pair =>
      obtain ⟨⟨wire,xs⟩,final⟩ := pair
      have translated := (output_partition_iff side h Prod.snd initial final r wire _).mp ⟨xs,run,rfl⟩
      obtain ⟨mine,theirs,l,other,projection⟩ := translated
      exact ⟨final,wire,mine,theirs,l,other,(congrArg (stageOf (pack final)) projection).trans (Except.ok.inj result)⟩
  · rintro ⟨final,wire,mine,theirs,l,other,output⟩
    obtain ⟨xs,run,projection⟩ := (output_partition_iff side h Prod.snd initial final r wire _).mpr
      ⟨mine,theirs,l,other,rfl⟩
    exact ⟨_,run,congrArg Except.ok ((congrArg (stageOf (pack final)) projection).trans output)⟩

/-- Types at the durable boundary. Signer effects are applied, in their admitted order,
to an independent authentication state by the enclosing ledger's rotation rule. -/
structure Schema where
  Private : Type
  Cell : Private → Type
  Public : Type
  Event : Type
  Publication : Type
  Note : Type
  Nullifier : Type
  Address : Type
  Binding : Type
  Signer : Type
  Auth : Type

abbrev Schema.Store (s : Schema) := ((a : s.Private) → s.Cell a) × s.Public
abbrev Schema.Output (s : Schema) := Effects s.Event s.Publication
abbrev Schema.Stage (s : Schema) := SettlementOutput.Stage s.Store s.Event s.Publication s.Note

structure Journal (s : Schema) where
  signers : List s.Signer := []
  notes : List s.Note := []
  spends : List s.Nullifier := []
  bindings : List (s.Address × s.Binding) := []

structure Delta (s : Schema) extends Journal s where
  cells : s.Store
  output : s.Output

structure Ledger (s : Schema) where
  cells : s.Store
  auth : s.Auth
  leaves : List (s.Note ⊕ s.Publication) := []
  spent : List s.Nullifier := []
  bindings : List (s.Address × s.Binding) := []

/-- A proof-backed payer has one spend and one replacement note. A failing update
(e.g. insufficient original funding) or failing public replay yields no fee branch. -/
structure Fee (s : Schema) (E : Type) where
  payer : s.Private
  presented : s.Address
  spend : s.Nullifier
  update : s.Cell payer → Except E (s.Cell payer × s.Note)
  replay : s.Public → Part (Except E (Stage s.Public s.Event s.Publication s.Note))

inductive Payment (s : Schema) (E : Type) where
  | absent
  | external
  | proof (fee : Fee s E)

def mainDelta {s : Schema} (j : Journal s) (st : s.Stage) : Delta s :=
  { j with notes := j.notes ++ st.extraNotes, cells := st.cells, output := st.output }

def externalDelta {s : Schema} (j : Journal s) (pre : s.Store) : Delta s :=
  { signers := j.signers, cells := pre, output := {} }

def feeDelta {s : Schema} {E : Type} [DecidableEq s.Private] [DecidableEq s.Address]
    (j : Journal s) (fee : Fee s E) (pre : s.Store) (payer : s.Cell fee.payer × s.Note)
    (st : Stage s.Public s.Event s.Publication s.Note) : Delta s :=
  { signers := j.signers, notes := payer.2 :: st.extraNotes, spends := [fee.spend],
    bindings := j.bindings.filter (fun item => item.1 == fee.presented),
    cells := ⟨Function.update pre.1 fee.payer payer.1,st.cells⟩, output := st.output }

def onFailure {s : Schema} {E : Type} [DecidableEq s.Private] [DecidableEq s.Address]
    (charged : E → Bool) (payment : Payment s E) (j : Journal s) (pre : s.Store)
    (cause : E) : Part (Outcome E (Delta s)) :=
  if charged cause then
    match payment with
    | .absent => Part.some (.rejected cause)
    | .external => Part.some (.reverted cause (externalDelta j pre))
    | .proof fee =>
      match fee.update (pre.1 fee.payer) with
      | .error reason => Part.some (.rejected reason)
      | .ok payer => (fee.replay pre.2).map fun
        | .error reason => .rejected reason
        | .ok st => .reverted cause (feeDelta j fee pre payer st)
  else Part.some (.rejected cause)

/-- A diverging main or selected fee replay has no durable outcome. A finite main
rejection never exposes its tentative successor or any prefix to fee replay. -/
def select {s : Schema} {E : Type} [DecidableEq s.Private] [DecidableEq s.Address]
    (admission : Option E) (charged : E → Bool) (payment : Payment s E) (j : Journal s)
    (main : s.Store → Part (Except E s.Stage)) (pre : s.Store) : Part (Outcome E (Delta s)) :=
  match admission with
  | some reason => Part.some (.rejected reason)
  | none => (main pre).bind fun
    | .ok st => Part.some (.main (mainDelta j st))
    | .error reason => onFailure charged payment j pre reason

/-- Independent characterization of finite receipts. It explicitly names the only
program result that can contribute to each selected branch. -/
inductive Selected {s : Schema} {E : Type} [DecidableEq s.Private] [DecidableEq s.Address]
    (admission : Option E) (charged : E → Bool) (payment : Payment s E) (j : Journal s)
    (main : s.Store → Part (Except E s.Stage)) (pre : s.Store) : Outcome E (Delta s) → Prop where
  | admission {e} : admission = some e → Selected admission charged payment j main pre (.rejected e)
  | main {st} : admission = none → .ok st ∈ main pre →
      Selected admission charged payment j main pre (.main (mainDelta j st))
  | structural {e} : admission = none → .error e ∈ main pre → charged e = false →
      Selected admission charged payment j main pre (.rejected e)
  | unfunded {e} : admission = none → .error e ∈ main pre → charged e = true → payment = .absent →
      Selected admission charged payment j main pre (.rejected e)
  | external {e} : admission = none → .error e ∈ main pre → charged e = true → payment = .external →
      Selected admission charged payment j main pre (.reverted e (externalDelta j pre))
  | badPayer {e fee reason} : admission = none → .error e ∈ main pre → charged e = true →
      payment = .proof fee → fee.update (pre.1 fee.payer) = .error reason →
      Selected admission charged payment j main pre (.rejected reason)
  | badReplay {e fee payer reason} : admission = none → .error e ∈ main pre → charged e = true →
      payment = .proof fee → fee.update (pre.1 fee.payer) = .ok payer → .error reason ∈ fee.replay pre.2 →
      Selected admission charged payment j main pre (.rejected reason)
  | fee {e fee payer st} : admission = none → .error e ∈ main pre → charged e = true →
      payment = .proof fee → fee.update (pre.1 fee.payer) = .ok payer → .ok st ∈ fee.replay pre.2 →
      Selected admission charged payment j main pre (.reverted e (feeDelta j fee pre payer st))

theorem mem_select_iff {s : Schema} {E : Type} [DecidableEq s.Private] [DecidableEq s.Address]
    {admission : Option E} {charged payment j main pre out} :
    out ∈ select (s := s) admission charged payment j main pre ↔
      Selected admission charged payment j main pre out := by
  constructor
  · intro run
    cases a : admission with
    | some e => simp [select,a] at run; subst out; exact .admission rfl
    | none =>
      simp only [select,a,Part.mem_bind_iff] at run
      obtain ⟨answer,seen,rest⟩ := run
      cases answer with
      | ok st => simp at rest; subst out; exact .main rfl seen
      | error e =>
        change out ∈ onFailure charged payment j pre e at rest
        cases c : charged e with
        | false => simp [onFailure,c] at rest; subst out; exact .structural rfl seen c
        | true =>
          cases p : payment with
          | absent => simp [onFailure,c,p] at rest; subst out; exact .unfunded rfl seen c rfl
          | external => simp [onFailure,c,p] at rest; subst out; exact .external rfl seen c rfl
          | proof fee =>
            cases update : fee.update (pre.1 fee.payer) with
            | error reason => simp [onFailure,c,p,update] at rest; subst out; exact .badPayer rfl seen c rfl update
            | ok payer =>
              simp only [onFailure,c,p,update,ite_true,Part.mem_map_iff] at rest
              obtain ⟨result,paid,rfl⟩ := rest
              cases result with
              | error reason => exact .badReplay rfl seen c rfl update paid
              | ok st => exact .fee rfl seen c rfl update paid
  · intro selected
    cases selected with
    | admission a => simp [select,a]
    | main a seen => simp [select,a,Part.mem_bind_iff]; exact ⟨_,seen,Part.mem_some _⟩
    | structural a seen c =>
      simp [select,a,Part.mem_bind_iff]; exact ⟨_,seen,by simp [onFailure,c]⟩
    | unfunded a seen c p | external a seen c p =>
      simp [select,a,Part.mem_bind_iff]; exact ⟨_,seen,by simp [onFailure,c,p]⟩
    | badPayer a seen c p update =>
      simp [select,a,Part.mem_bind_iff]; exact ⟨_,seen,by simp [onFailure,c,p,update]⟩
    | badReplay a seen c p update result | fee a seen c p update result =>
      simp [select,a,Part.mem_bind_iff]
      exact ⟨_,seen,by simp [onFailure,c,p,update,Part.mem_map_iff]; exact ⟨_,result,rfl⟩⟩

def applyDelta {s : Schema} (rotate : s.Auth → s.Signer → s.Auth) (pre : Ledger s) (d : Delta s) :
    Ledger s × List s.Event :=
  (⟨d.cells,d.signers.foldl rotate pre.auth,
    pre.leaves ++ d.notes.map Sum.inl ++ d.output.publications.map Sum.inr,
    pre.spent ++ d.spends,pre.bindings ++ d.bindings⟩,d.output.events)

def applySelected {s : Schema} {E : Type} (validate : Ledger s → Delta s → Option E)
    (rotate : s.Auth → s.Signer → s.Auth) (pre : Ledger s) :
    Outcome E (Delta s) → Outcome E (Ledger s × List s.Event)
  | .rejected e => .rejected e
  | .main d => match validate pre d with
    | some reason => .rejected reason
    | none => .main (applyDelta rotate pre d)
  | .reverted e d => match validate pre d with
    | some reason => .rejected reason
    | none => .reverted e (applyDelta rotate pre d)

def settle {s : Schema} {E : Type} [DecidableEq s.Private] [DecidableEq s.Address]
    (admission : Option E) (charged : E → Bool) (payment : Payment s E) (j : Journal s)
    (main : s.Store → Part (Except E s.Stage)) (validate : Ledger s → Delta s → Option E)
    (rotate : s.Auth → s.Signer → s.Auth) (pre : Ledger s) :
    Part (Outcome E (Ledger s × List s.Event)) :=
  (select admission charged payment j main pre.cells).map (applySelected validate rotate pre)

theorem mem_settle_iff {s : Schema} {E : Type} [DecidableEq s.Private] [DecidableEq s.Address]
    {admission : Option E} {charged payment j main validate rotate pre out} :
    out ∈ settle (s := s) admission charged payment j main validate rotate pre ↔
      ∃ selected, Selected admission charged payment j main pre.cells selected ∧
        applySelected validate rotate pre selected = out := by
  simp [settle,Part.mem_map_iff,mem_select_iff]

def durable {s : Schema} {E : Type} (pre : Ledger s) :
    Outcome E (Ledger s × List s.Event) → Ledger s × List s.Event
  | .rejected _ => (pre,[])
  | .main actual | .reverted _ actual => actual

theorem fee_frames_other_private {s : Schema} {E : Type} [DecidableEq s.Private] [DecidableEq s.Address]
    (j : Journal s) (fee : Fee s E) (pre : s.Store) (payer : s.Cell fee.payer × s.Note)
    (st : Stage s.Public s.Event s.Publication s.Note) {other : s.Private} (different : other ≠ fee.payer) :
    (feeDelta j fee pre payer st).cells.1 other = pre.1 other :=
  Function.update_of_ne different ..

theorem external_observations {s : Schema} (rotate : s.Auth → s.Signer → s.Auth)
    (j : Journal s) (pre : Ledger s) :
    applyDelta rotate pre (externalDelta j pre.cells) =
      ({pre with auth := j.signers.foldl rotate pre.auth},[]) := by
  simp [applyDelta,externalDelta]

theorem rejected_observations {s : Schema} {E : Type} (pre : Ledger s) (reason : E) :
    durable pre (.rejected reason) = (pre,[]) := rfl

end LEE.Component.SettlementOutput
