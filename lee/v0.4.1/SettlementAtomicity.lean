import SettlementAtomicityApply

/-! # Metered settlement at LEE v0.4.1

The selector follows `validated_state_diff/mod.rs:160–213,343–510,612–649`.
An admitted main public run and a fallback public run have separate staging
areas. Each receives the validation head. The application head may differ.
The guest language abstracts metering, validity and guest computation to
successful addressed updates or classified failures. It admits ordered public
writes, events, publications and commitments from the public backend. Private
admission, proof verification and account-data encodings are interfaces. The
transaction selector follows the privacy-preserving entry. Its admission field
summarizes stateless and journal-shape checks, signer authentication, validity,
commitment freshness, historical roots, spent tags, binding freshness, proof
verification and main request construction on the particular validation head.
An absent admission error is assumed to be justified by those checks. The
public-only metered entry's chargeable branch always keeps its signers; here
that branch is represented by no proof fallback and `externalFee = true`.
-/
set_option autoImplicit false
namespace LEE.V041.SettlementAtomicity
open SpendBinding (Commitment)
open LEE.Settlement (Outcome)

structure Credit where
  presentedSender : Nat
  recipient : Nat
  amount : Nat
  deriving DecidableEq

structure Fallback where
  spend : Spend
  commitment : Commitment
  crossing : Credit
  deriving DecidableEq

/-- The private fee witness separates the canonical payer from its presentation.
The spend and successor nonce are the same ones used for the main payer action. -/
structure Payer where
  owner : Nat
  spend : Spend
  nextNonce : Nat
  preBalance : Nat
  otherPreData : List UInt8

/-- In the circuit the last crossing matching the native fee recipient and
credit payload supplies the fallback crossing. The fee successor starts with
the predecessor's other fields, regardless of tentative main writes. The
input list here projects just private-to-public native credits from the wire.
`encode` stands for the native balance update in the tagged account data. -/
def feeOnly (encode : Nat → List UInt8 → List UInt8) (payer : Payer)
    (recipient amount : Nat) (credits : List Credit) : Option Fallback := do
  if payer.preBalance < amount then none else
  let crossing ← credits.reverse.find? fun c => c.recipient == recipient && c.amount == amount
  return ⟨payer.spend, .account payer.owner
    ⟨payer.nextNonce, encode (payer.preBalance - amount) payer.otherPreData⟩, crossing⟩

theorem feeOnly_output {encode payer recipient amount credits fb}
    (built : feeOnly encode payer recipient amount credits = some fb) :
    amount ≤ payer.preBalance ∧ fb.spend = payer.spend ∧ fb.commitment =
      .account payer.owner ⟨payer.nextNonce,encode (payer.preBalance-amount) payer.otherPreData⟩ ∧
    credits.reverse.find? (fun c => c.recipient == recipient && c.amount == amount) = some fb.crossing := by
  unfold feeOnly at built
  split at built
  · contradiction
  · rename_i enough
    cases found : credits.reverse.find? (fun c => c.recipient == recipient && c.amount == amount) with
    | none => simp [found] at built
    | some c => simp [found] at built; subst fb; exact ⟨Nat.le_of_not_lt enough,rfl,rfl,rfl⟩

theorem feeOnly_missing_iff {encode payer recipient amount credits} :
    feeOnly encode payer recipient amount credits = none ↔
      payer.preBalance < amount ∨
      credits.reverse.find? (fun c => c.recipient == recipient && c.amount == amount) = none := by
  by_cases short : payer.preBalance < amount
  · simp [feeOnly,short]
  · cases found : credits.reverse.find? (fun c => c.recipient == recipient && c.amount == amount) <;>
      simp [feeOnly,short,found]

structure Response where
  data : Nat
  events : List Nat := []
  published : List Publication := []
  extraNotes : List Commitment := []

structure Invocation where
  address : Nat
  receive : PublicAccount → Except Fault Response

structure Stage where
  writes : List (Nat × PublicAccount) := []
  events : List Nat := []
  published : List Publication := []
  extraNotes : List Commitment := []

/-- Failed runs expose the prefix to the model. The selector decides whether
that prefix may enter the durable diff. -/
def execute (head : Ledger) (st : Stage) : List Invocation → Stage × Option Fault
  | [] => (st,none)
  | call::rest =>
    let old := ((st.writes.lookup call.address).orElse (fun _ => head.accounts call.address)).getD {}
    match call.receive old with
    | .error e => (st,some e)
    | .ok out => execute head
        ⟨(call.address,{old with data := out.data})::st.writes, st.events ++ out.events,
          st.published ++ out.published, st.extraNotes ++ out.extraNotes⟩ rest

structure Journal where
  notes : List Commitment := []
  spends : List Spend := []
  bindings : List Binding := []
  privatePublished : List Publication := []

structure Tx where
  /-- A failed stateless, authentication, head or proof check precedes charging. -/
  admission : Option Fault := none
  signers : List (Nat × Nat) := []
  main : List Invocation := []
  journal : Journal := {}
  externalFee : Bool := false
  /-- Verified fallback output. `feeOnly` supplies the symbolic circuit image. -/
  fallback : Option Fallback := none

/-- Insert the payer at its nullifier position, independent of the ordering of
the published main commitments. Both branches derive their proof spend from
this payer input. The other nullifier rows can precede or follow it. -/
def withPayer (tx : Tx) (before after : List Spend) (payer : Payer)
    (encode : Nat → List UInt8 → List UInt8) (recipient amount : Nat) (credits : List Credit) : Tx :=
  {tx with journal := {tx.journal with spends := before ++ payer.spend :: after},
           fallback := feeOnly encode payer recipient amount credits}

theorem payer_spend_is_shared {tx before after payer encode recipient amount credits fb}
    (fallback : (withPayer tx before after payer encode recipient amount credits).fallback = some fb) :
    fb.spend = payer.spend ∧
    fb.spend ∈ (withPayer tx before after payer encode recipient amount credits).journal.spends ∧
    fb.commitment = .account payer.owner
      ⟨payer.nextNonce,encode (payer.preBalance - amount) payer.otherPreData⟩ := by
  obtain ⟨_,same,note,_⟩ := feeOnly_output fallback
  exact ⟨same,by simp [withPayer,same],note⟩

abbrev Replay := Credit → List Invocation

/-- The tagged native `Credit` arm (`core/src/native_token.rs:71–79`) on
authenticated native-program origins and successfully decoded balances.
It updates the recipient alone, with no events, publications or child calls. -/
def nativeCredit (limit : Nat) : Replay := fun credit =>
  [⟨credit.recipient, fun account =>
    if account.data + credit.amount ≤ limit then .ok {data := account.data + credit.amount}
    else .error .creditOverflow⟩]

def payerBindings (all : List Binding) (c : Credit) :=
  all.filter fun binding => binding.1 == c.presentedSender

def trial (s : Ledger) (work : List Invocation) (bindings : List Binding)
    (privatePublished : List Publication) : Except Fault Stage :=
  match execute s {} work with
  | (_,some e) => .error e
  | (st,none) =>
    match unsupported s bindings (st.published ++ privatePublished) with
    | some e => .error e
    | none => .ok st

def mainTrial (s : Ledger) (tx : Tx) :=
  trial s tx.main tx.journal.bindings tx.journal.privatePublished

def fallbackTrial (s : Ledger) (replay : Replay) (tx : Tx) (fb : Fallback) :
    Except Fault Stage :=
  if fb.commitment ∈ s.registered then .error .staleCommitment
  else trial s (replay fb.crossing) (payerBindings tx.journal.bindings fb.crossing) []

/-- The actual stage can contain several writes to one account. Its final
value is compared with the validation head before materializing the public
diff. A first-executed account is registered even if the data is empty. -/
def netWrites (s : Ledger) : List (Nat × PublicAccount) → List (Nat × PublicAccount)
  | [] => []
  | (a,v)::rest =>
    let others := (netWrites s rest).filter (fun p => p.1 != a)
    if s.accounts a = some v then others else (a,v)::others

private theorem lookup_without {α : Type} (xs : List (Nat × α)) (a k : Nat) :
    (xs.filter (fun p => p.1 != k)).lookup a = if a = k then none else xs.lookup a := by
  induction xs with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨n,v⟩ := head
    by_cases drop : n = k <;> by_cases hit : a = n <;> by_cases same : a = k <;>
      simp_all [List.lookup,List.filter_cons,beq_eq_false_iff_ne.mpr] <;> assumption

/-- Lookup-level characterization independent of duplicate removal order. -/
theorem netWrites_lookup (s : Ledger) (xs : List (Nat × PublicAccount)) (a : Nat) :
    (netWrites s xs).lookup a =
      match xs.lookup a with
      | none => none
      | some v => if s.accounts a = some v then none else some v := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨n,v⟩ := head
    by_cases unchanged : s.accounts n = some v <;> by_cases hit : a = n <;>
      simp_all [netWrites,List.lookup,lookup_without,beq_eq_false_iff_ne.mpr]

private def merge (s : Ledger) (seed : Diff) (st : Stage) : Diff :=
  {seed with writes := netWrites s st.writes, notes := seed.notes ++ st.extraNotes, events := st.events,
             published := st.published ++ seed.published}

private def onFailure (s : Ledger) (replay : Replay) (tx : Tx) (err : Fault) : Outcome Fault Diff :=
  if !err.charged then .rejected err else
  match tx.fallback with
  | some fb =>
    match fallbackTrial s replay tx fb with
    | .error e => .rejected e
    | .ok st =>
      let seed : Diff := {signers := tx.signers, notes := [fb.commitment], spends := [fb.spend],
                          bindings := payerBindings tx.journal.bindings fb.crossing}
      .reverted err (merge s seed st)
  | none => if tx.externalFee then .reverted err {signers := tx.signers} else .rejected err

def mainDiff (s : Ledger) (tx : Tx) (st : Stage) : Diff :=
  let seed : Diff := {signers := tx.signers, notes := tx.journal.notes, spends := tx.journal.spends,
                      bindings := tx.journal.bindings, published := tx.journal.privatePublished}
  merge s seed st

/-- Selection after admission accepts the result of one staged execution.
Both the invocation model and the indexed public replay use this branch policy. -/
def selectTrial (s : Ledger) (replay : Replay) (tx : Tx) : Except Fault Stage → Outcome Fault Diff
  | .error e => onFailure s replay tx e
  | .ok st => .main (mainDiff s tx st)

def selectResult (s : Ledger) (replay : Replay) (tx : Tx) (result : Except Fault Stage) :
    Outcome Fault Diff :=
  match tx.admission with
  | some e => .rejected e
  | none => selectTrial s replay tx result

def select (s : Ledger) (replay : Replay) (tx : Tx) : Outcome Fault Diff :=
  selectResult s replay tx (mainTrial s tx)

theorem selectTrial_main_iff {s replay tx result d} :
    selectTrial s replay tx result = .main d ↔ ∃ st, result = .ok st ∧ mainDiff s tx st = d := by
  cases result with
  | ok st => simp [selectTrial]
  | error e =>
    simp [selectTrial]
    unfold onFailure
    split
    · simp
    · split
      · split <;> simp
      · split <;> simp

theorem selectTrial_external {s replay tx e} (charged : e.charged = true)
    (externalFee : tx.externalFee = true) (noFallback : tx.fallback = none) :
    selectTrial s replay tx (.error e) = .reverted e {signers := tx.signers} := by
  simp [selectTrial,onFailure,charged,externalFee,noFallback]

theorem selectTrial_fallback {s replay tx e fb st} (charged : e.charged = true)
    (fee : tx.fallback = some fb) (success : fallbackTrial s replay tx fb = .ok st) :
    selectTrial s replay tx (.error e) = .reverted e
      ⟨tx.signers, netWrites s st.writes, fb.commitment :: st.extraNotes, [fb.spend],
       st.events, st.published, payerBindings tx.journal.bindings fb.crossing⟩ := by
  simp [selectTrial,onFailure,charged,fee,success,merge]

theorem selectTrial_failed_fallback {s replay tx e fb reason} (charged : e.charged = true)
    (fee : tx.fallback = some fb) (failure : fallbackTrial s replay tx fb = .error reason) :
    selectTrial s replay tx (.error e) = .rejected reason := by
  simp [selectTrial,onFailure,charged,fee,failure]

def applySelected (r : List Commitment → Nat) (s : Ledger) :
    Outcome Fault Diff → Outcome Fault (Ledger × List Nat)
  | .rejected e => .rejected e
  | .main d => match applyDiff r s d with
    | .error e => .rejected e
    | .ok out => .main out
  | .reverted cause d => match applyDiff r s d with
    | .error e => .rejected e
    | .ok out => .reverted cause out

def settle (r : List Commitment → Nat) (validationHead applicationHead : Ledger)
    (replay : Replay) (tx : Tx) :=
  applySelected r applicationHead (select validationHead replay tx)

/-- Read the durable state after the operation. Rejection preserves the current
application head even if it differs from the earlier validation head. -/
def durable (head : Ledger) : Outcome Fault (Ledger × List Nat) → Ledger
  | .rejected _ => head
  | .main (s,_) | .reverted _ (s,_) => s

def receipt : Outcome Fault (Ledger × List Nat) → List Nat
  | .rejected _ => []
  | .main (_,xs) | .reverted _ (_,xs) => xs

/-- Independent branch receipts enumerate their fields directly. The selection
implementation seeds a diff before adding the results of its public run. -/
inductive SelectionFor (s : Ledger) (replay : Replay) (tx : Tx) (result : Except Fault Stage) : Outcome Fault Diff → Prop where
  | admission {e} : tx.admission = some e → SelectionFor s replay tx result (.rejected e)
  | main {st} : tx.admission = none → result = .ok st →
      SelectionFor s replay tx result (.main ⟨tx.signers,netWrites s st.writes,tx.journal.notes ++ st.extraNotes,
        tx.journal.spends,st.events,st.published ++ tx.journal.privatePublished,tx.journal.bindings⟩)
  | structural {e} : tx.admission = none → result = .error e → e.charged = false →
      SelectionFor s replay tx result (.rejected e)
  | external {e} : tx.admission = none → result = .error e → e.charged = true →
      tx.fallback = none → tx.externalFee = true →
      SelectionFor s replay tx result (.reverted e ⟨tx.signers,[],[],[],[],[],[]⟩)
  | unfunded {e} : tx.admission = none → result = .error e → e.charged = true →
      tx.fallback = none → tx.externalFee = false → SelectionFor s replay tx result (.rejected e)
  | fallback {e fb st} : tx.admission = none → result = .error e → e.charged = true →
      tx.fallback = some fb → fallbackTrial s replay tx fb = .ok st →
      SelectionFor s replay tx result (.reverted e ⟨tx.signers,netWrites s st.writes,fb.commitment :: st.extraNotes,
        [fb.spend],st.events,st.published,payerBindings tx.journal.bindings fb.crossing⟩)
  | failedFallback {e fb reason} : tx.admission = none → result = .error e →
      e.charged = true → tx.fallback = some fb → fallbackTrial s replay tx fb = .error reason →
      SelectionFor s replay tx result (.rejected reason)

private theorem selection_sound {s replay tx result} : SelectionFor s replay tx result (selectResult s replay tx result) := by
  cases admission : tx.admission with
  | some e => simpa [selectResult,selectTrial,mainDiff,admission] using SelectionFor.admission (result := result) (s := s) (replay := replay) admission
  | none =>
    cases app : result with
    | ok st => simpa [selectResult,selectTrial,mainDiff,admission,app,merge] using SelectionFor.main (replay := replay) admission app
    | error err =>
      cases ch : err.charged with
      | false => simpa [selectResult,selectTrial,mainDiff,onFailure,admission,app,ch] using SelectionFor.structural (replay := replay) admission app ch
      | true =>
        cases fb : tx.fallback with
        | none =>
          cases fee : tx.externalFee with
          | false => simpa [selectResult,selectTrial,mainDiff,onFailure,admission,app,ch,fb,fee] using
              SelectionFor.unfunded (replay := replay) admission app ch fb fee
          | true => simpa [selectResult,selectTrial,mainDiff,onFailure,admission,app,ch,fb,fee] using
              SelectionFor.external (replay := replay) admission app ch fb fee
        | some f =>
          cases fee : fallbackTrial s replay tx f with
          | error e => simpa [selectResult,selectTrial,mainDiff,onFailure,admission,app,ch,fb,fee] using
              SelectionFor.failedFallback admission app ch fb fee
          | ok st => simpa [selectResult,selectTrial,mainDiff,onFailure,admission,app,ch,fb,fee,merge] using
              SelectionFor.fallback admission app ch fb fee

theorem selectResult_iff {s replay tx result out} : selectResult s replay tx result = out ↔ SelectionFor s replay tx result out := by
  constructor
  · rintro rfl; exact selection_sound
  · intro sel
    cases sel <;> simp_all [selectResult,selectTrial,mainDiff,onFailure,merge]

/-- The invocation-based entry is the specialization to its own completed trial. -/
abbrev Selection (s : Ledger) (replay : Replay) (tx : Tx) :=
  SelectionFor s replay tx (mainTrial s tx)

namespace Selection
export SelectionFor (admission main structural external unfunded fallback failedFallback)
end Selection

theorem select_iff {s replay tx out} : select s replay tx = out ↔ Selection s replay tx out :=
  selectResult_iff

/-- Successful selection and valid application are distinct stages. A stale
or malformed selected diff leaves no durable state or events. -/
inductive Application (r : List Commitment → Nat) (s : Ledger) :
    Outcome Fault Diff → Outcome Fault (Ledger × List Nat) → Prop where
  | rejected {e} : Application r s (.rejected e) (.rejected e)
  | main {d f xs} : Applied r s d f xs → Application r s (.main d) (.main (f,xs))
  | reverted {d f xs cause} : Applied r s d f xs →
      Application r s (.reverted cause d) (.reverted cause (f,xs))
  | mainRejected {d e} : preflight s d = some e → Application r s (.main d) (.rejected e)
  | revertRejected {d e cause} : preflight s d = some e →
      Application r s (.reverted cause d) (.rejected e)

theorem application_iff {r s chosen out} : applySelected r s chosen = out ↔ Application r s chosen out := by
  constructor
  · rintro rfl
    cases chosen with
    | rejected e => exact .rejected
    | main d =>
      cases eq : applyDiff r s d with
      | error e => simpa [applySelected,eq] using Application.mainRejected (r := r) (apply_error_iff.mp eq)
      | ok pair =>
        obtain ⟨f,xs⟩ := pair
        simpa [applySelected,eq] using Application.main (apply_ok_iff.mp eq)
    | reverted cause d =>
      cases eq : applyDiff r s d with
      | error e => simpa [applySelected,eq] using Application.revertRejected (r := r) (cause := cause) (apply_error_iff.mp eq)
      | ok pair =>
        obtain ⟨f,xs⟩ := pair
        simpa [applySelected,eq] using Application.reverted (cause := cause) (apply_ok_iff.mp eq)
  · intro applied
    cases applied with
    | rejected => rfl
    | main ok | reverted ok => simp [applySelected,apply_ok_iff.mpr ok]
    | mainRejected check | revertRejected check => simp [applySelected,apply_error_iff.mpr check]

theorem settle_iff {r validation live replay tx out} :
    settle r validation live replay tx = out ↔
      ∃ chosen, Selection validation replay tx chosen ∧ Application r live chosen out := by
  constructor
  · intro eq; exact ⟨_,selection_sound,application_iff.mp eq⟩
  · rintro ⟨chosen,sel,applied⟩
    unfold settle
    rw [select_iff.mpr sel]
    exact application_iff.mpr applied

theorem rejection_preserves {r validation live replay tx e}
    (rejected : settle r validation live replay tx = .rejected e) :
    durable live (settle r validation live replay tx) = live ∧
    receipt (settle r validation live replay tx) = [] := by simp [rejected,durable,receipt]

private theorem revert_applied {r live d cause f xs} :
    applySelected r live (.reverted cause d) = .reverted cause (f,xs) ↔ Applied r live d f xs := by
  rw [application_iff]
  exact ⟨fun run => by cases run with | reverted ok => exact ok,Application.reverted⟩

theorem external_revert_iff {r pre live replay tx e f xs}
    (admitted : tx.admission = none) (failed : mainTrial pre tx = .error e)
    (charge : e.charged = true) (noProofFee : tx.fallback = none) (externalFee : tx.externalFee = true) :
    settle r pre live replay tx = .reverted e (f,xs) ↔
      Applied r live ⟨tx.signers,[],[],[],[],[],[]⟩ f xs := by
  unfold settle
  rw [select_iff.mpr (Selection.external admitted failed charge noProofFee externalFee),revert_applied]

/-- The public stage in this equation comes from executing the crossing on the
original validation ledger with an empty staging area. The main action's other
notes, spends, bindings and publications are absent from every post-state field. -/
theorem fee_revert_iff {r pre live replay tx e fb st f xs}
    (admitted : tx.admission = none) (failed : mainTrial pre tx = .error e) (charge : e.charged = true)
    (fee : tx.fallback = some fb) (fresh : fb.commitment ∉ pre.registered)
    (publicRun : execute pre {} (replay fb.crossing) = (st,none))
    (bound : unsupported pre (payerBindings tx.journal.bindings fb.crossing) st.published = none) :
    settle r pre live replay tx = .reverted e (f,xs) ↔
      Applied r live ⟨tx.signers,netWrites pre st.writes,fb.commitment :: st.extraNotes,[fb.spend],
        st.events,st.published,payerBindings tx.journal.bindings fb.crossing⟩ f xs := by
  have trialOk : fallbackTrial pre replay tx fb = .ok st := by
    simp [fallbackTrial,fresh,trial,publicRun,bound]
  unfold settle
  rw [select_iff.mpr (Selection.fallback admitted failed charge fee trialOk),revert_applied]

def nativeRecipient (pre : Ledger) (c : Credit) : PublicAccount :=
  (pre.accounts c.recipient).getD {}

def creditedAccount (pre : Ledger) (c : Credit) : PublicAccount :=
  {nativeRecipient pre c with data := (nativeRecipient pre c).data + c.amount}

def creditWrites (pre : Ledger) (c : Credit) :=
  if pre.accounts c.recipient = some (creditedAccount pre c) then []
  else [(c.recipient,creditedAccount pre c)]

/-- For the authentic, decoded native fee credit the general public replay
reduces to a concrete credit computed from the original recipient balance. -/
theorem native_fee_revert_iff {r pre live tx e fb f xs limit}
    (admitted : tx.admission = none) (failed : mainTrial pre tx = .error e) (charge : e.charged = true)
    (fee : tx.fallback = some fb) (fresh : fb.commitment ∉ pre.registered)
    (fits : (nativeRecipient pre fb.crossing).data + fb.crossing.amount ≤ limit) :
    settle r pre live (nativeCredit limit) tx = .reverted e (f,xs) ↔
      Applied r live ⟨tx.signers,creditWrites pre fb.crossing,
        [fb.commitment],[fb.spend],[],[],payerBindings tx.journal.bindings fb.crossing⟩ f xs := by
  apply fee_revert_iff (st := {writes := [(fb.crossing.recipient,{nativeRecipient pre fb.crossing with
    data := (nativeRecipient pre fb.crossing).data + fb.crossing.amount})]}) admitted failed charge fee fresh
  · unfold nativeRecipient at fits
    simp [nativeCredit,execute,nativeRecipient,fits]
  · rfl

/-- Different failed main runs, including their tentative public effects and
their nonpayer private actions, may have the same fee-only settlement. Only
the main error, signers and the bindings for the crossing sender are shared. -/
theorem failed_main_irrelevant {r pre live replay a b err fb}
    (admitA : a.admission = none) (admitB : b.admission = none)
    (failA : mainTrial pre a = .error err) (failB : mainTrial pre b = .error err)
    (feeA : a.fallback = some fb) (feeB : b.fallback = some fb)
    (signers : a.signers = b.signers)
    (bindings : payerBindings a.journal.bindings fb.crossing = payerBindings b.journal.bindings fb.crossing) :
    settle r pre live replay a = settle r pre live replay b := by
  simp [settle,select,selectResult,selectTrial,admitA,admitB,failA,failB,onFailure,feeA,feeB,signers,fallbackTrial,bindings]

end LEE.V041.SettlementAtomicity
