import ActorBisimulation

/-!
# LEE hybrid execution

The boundary model describes finite executions of two communicating machines
and instantiates replay with a public native balance and one tracked private
nullifier per successful action. The actor coalgebra models one delivered
input at a time. The property catalogue gives the release correspondence and scope.
-/
set_option autoImplicit false
namespace LEE

structure Machine (Event State : Type) where
  internal : State → State → Prop
  shared : State → Event → State → Prop

inductive Local {S : Type} (step : S → S → Prop) : S → S → Prop where
  | done {s} : Local step s s
  | more {s u t} : step s u → Local step u t → Local step s t

/-- A local path, with any finite number of internal steps between crossings. -/
inductive Path {E S : Type} (m : Machine E S) : S → List E → S → Prop where
  | finish {s t} : Local m.internal s t → Path m s [] t
  | event {s u v t e w} :
      Local m.internal s u → m.shared u e v → Path m v w t → Path m s (e :: w) t

/-- Whole executions, generated one small step at a time. -/
inductive Joint {E H L : Type} (p : Machine E H) (u : Machine E L) :
    H → L → List E → H → L → Prop where
  | halt {h l} : Joint p u h l [] h l
  | priv {h a l w h' l'} :
      p.internal h a → Joint p u a l w h' l' → Joint p u h l w h' l'
  | pub {h l b w h' l'} :
      u.internal l b → Joint p u h b w h' l' → Joint p u h l w h' l'
  | sync {h a l b e w h' l'} :
      p.shared h e a → u.shared l e b → Joint p u a b w h' l' →
      Joint p u h l (e :: w) h' l'

section Composition
variable {E S H L : Type} {m : Machine E S} {p : Machine E H} {u : Machine E L}

private theorem prefixLocal {s x t : S} {w : List E}
    (step : m.internal s x) (rest : Path m x w t) : Path m s w t := by
  cases rest with
  | finish steps => exact .finish (.more step steps)
  | event steps crossing tail => exact .event (.more step steps) crossing tail

theorem project {h h' : H} {l l' : L} {w : List E}
    (run : Joint p u h l w h' l') : Path p h w h' ∧ Path u l w l' := by
  induction run with
  | halt => exact ⟨.finish .done, .finish .done⟩
  | priv step _ ih => exact ⟨prefixLocal step ih.1, ih.2⟩
  | pub step _ ih => exact ⟨ih.1, prefixLocal step ih.2⟩
  | sync first second _ ih => exact ⟨.event .done first ih.1, .event .done second ih.2⟩

private theorem prefixPrivate {s t : H} (steps : Local p.internal s t)
    {l l' : L} {h' : H} {w : List E} :
    Joint p u t l w h' l' → Joint p u s l w h' l' := by
  induction steps with
  | done => exact id
  | more step _ ih => exact fun j => .priv step (ih j)

private theorem prefixPublic {s t : L} (steps : Local u.internal s t)
    {h h' : H} {l' : L} {w : List E} :
    Joint p u h t w h' l' → Joint p u h s w h' l' := by
  induction steps with
  | done => exact id
  | more step _ ih => exact fun j => .pub step (ih j)

theorem compose {h h' : H} {l l' : L} {w : List E}
    (priv : Path p h w h') (pub : Path u l w l') : Joint p u h l w h' l' := by
  induction priv generalizing l l' with
  | finish steps =>
    cases pub with
    | finish other => exact prefixPrivate steps (prefixPublic other .halt)
  | event steps crossing _ ih =>
    cases pub with
    | event other next tail =>
      exact prefixPrivate steps (prefixPublic other (.sync crossing next (ih tail)))

theorem split_iff_joint {h h' : H} {l l' : L} {w : List E} :
    (Path p h w h' ∧ Path u l w l') ↔ Joint p u h l w h' l' :=
  ⟨fun ⟨a, b⟩ => compose a b, project⟩

def Offers (p : Machine E H) (terminal : H → Prop) (h : H) (w : List E) : Prop :=
  ∃ h', Path p h w h' ∧ terminal h'

def Seen (p : Machine E H) (u : Machine E L) (terminal : H → Prop)
    (h : H) (l : L) (w : List E) (l' : L) : Prop :=
  ∃ h', Joint p u h l w h' l' ∧ terminal h'

private theorem transportObservation {terminal : H → Prop} {a b : H}
    (includeWords : ∀ w, Offers p terminal a w → Offers p terminal b w)
    {l l' : L} {w : List E} :
    Seen p u terminal a l w l' → Seen p u terminal b l w l' := by
  rintro ⟨_, whole, finished⟩
  obtain ⟨privatePath, publicPath⟩ := project whole
  obtain ⟨other, alternate, finished'⟩ := includeWords w ⟨_, privatePath, finished⟩
  exact ⟨other, compose alternate publicPath, finished'⟩

/-- Equal completed boundary languages imply equal possible public observations
    in every public context. The observer sees the word and public endpoint. -/
theorem same_observations {terminal : H → Prop} {a b : H}
    (same : ∀ w, Offers p terminal a w ↔ Offers p terminal b w)
    {l l' : L} {w : List E} :
    Seen p u terminal a l w l' ↔ Seen p u terminal b l w l' :=
  ⟨transportObservation (fun x => (same x).mp), transportObservation (fun x => (same x).mpr)⟩
end Composition

/-! ## Live replay as a machine

A partial public handler decides each crossing using its current state. The
following equivalence connects executable replay to the composition theorem.
-/
section Replay
variable {E S : Type}

def deterministic (step : S → E → Option S) : Machine E S where
  internal := fun _ _ => False
  shared := fun s e t => step s e = some t

def replay (step : S → E → Option S) (s : S) : List E → Option S
  | [] => some s
  | e :: rest => (step s e).bind (fun t => replay step t rest)

private theorem noInternal {s t : S} (steps : Local (fun _ _ : S => False) s t) : s = t := by
  cases steps with
  | done => rfl
  | more impossible _ => exact False.elim impossible

theorem replay_iff_path (step : S → E → Option S) {s t : S} {w : List E} :
    replay step s w = some t ↔ Path (deterministic step) s w t := by
  constructor
  · intro ok
    induction w generalizing s with
    | nil => cases ok; exact .finish .done
    | cons e rest ih =>
      cases hs : step s e with
      | none => simp [replay, hs] at ok
      | some next => exact .event .done hs (ih (by simpa [replay, hs] using ok))
  · intro run
    induction run with
    | finish steps => exact congrArg some (noInternal steps)
    | event steps crossing _ ih =>
      cases noInternal steps
      change step _ _ = some _ at crossing
      simp [replay, crossing, ih]
end Replay

/-! ## A credit and a read crossing the same boundary

Endpoints, sender presentation and grants are fixed. A credit carries its
amount into public execution. A read sends the public actor's reply back into
the private subtree. The two closing markers represent different subtrees.
The release view is the exact balance. Other views are design experiments.
-/

inductive Event where
  | credit (amount : Nat) | readBalance | answer (value : Nat) | endPrivate | endPublic

inductive Control where
  | ready (balance : Nat) | replying (balance : Nat) | inCallback (balance : Nat)
  | closing (balance : Nat) | finished (balance : Nat)

def publicStep (view : Nat → Nat) (cap : Nat) : Control → Event → Option Control
  | .ready b, .credit amount => if b + amount ≤ cap then some (.closing (b + amount)) else none
  | .ready b, .readBalance => some (.replying b)
  | .replying b, .answer value => if value = view b then some (.inCallback b) else none
  | .inCallback b, .endPrivate => some (.closing b)
  | .closing b, .endPublic => some (.finished b)
  | _, _ => none

structure Receipt where
  nullifier : Nat
  word : List Event

def credit (n amount : Nat) : Receipt := ⟨n, [.credit amount, .endPublic]⟩
def readAt (n answer : Nat) : Receipt :=
  ⟨n, [.readBalance, .answer answer, .endPrivate, .endPublic]⟩

structure Ledger where
  balance : Nat
  spent : List Nat

/-- Successful application in the projection, conditional on a certified private
    path, recognized roots and fixed unaffected context. The cap models overflow. -/
def Commits (view : Nat → Nat) (cap : Nat) (s : Ledger) (r : Receipt) (t : Ledger) : Prop :=
  r.nullifier ∉ s.spent ∧
  replay (publicStep view cap) (.ready s.balance) r.word = some (.finished t.balance) ∧
  t.spent = r.nullifier :: s.spent

theorem commit_has_joint_execution {H : Type} {p : Machine Event H} {h h' : H}
    {view : Nat → Nat} {cap : Nat} {s t : Ledger} {r : Receipt}
    (certified : Path p h r.word h') (commit : Commits view cap s r t) :
    Joint p (deterministic (publicStep view cap)) h (.ready s.balance) r.word h' (.finished t.balance) :=
  compose certified ((replay_iff_path _).mp commit.2.1)

theorem commit_deterministic {view : Nat → Nat} {cap : Nat} {s a b : Ledger} {r : Receipt}
    (left : Commits view cap s r a) (right : Commits view cap s r b) : a = b := by
  have sameBalance : a.balance = b.balance := by
    simpa using left.2.1.symm.trans right.2.1
  have sameNotes := left.2.2.trans right.2.2.symm
  cases a
  cases b
  simp_all

inductive History (view : Nat → Nat) (cap : Nat) : Ledger → List Receipt → Ledger → Prop where
  | nil {s} : History view cap s [] s
  | cons {s u t r rest} :
      Commits view cap s r u → History view cap u rest t → History view cap s (r :: rest) t

theorem history_deterministic {view : Nat → Nat} {cap : Nat} {s a b : Ledger} {rs : List Receipt}
    (left : History view cap s rs a) (right : History view cap s rs b) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | cons first _ ih =>
    cases right with
    | cons second rest =>
      cases commit_deterministic first second
      exact ih rest

private def controlBalance : Control → Nat
  | .ready b | .replying b | .inCallback b | .closing b | .finished b => b

private theorem step_preserves_capacity {view : Nat → Nat} {cap : Nat} {s t : Control} {e : Event}
    (fits : controlBalance s ≤ cap) (ok : publicStep view cap s e = some t) : controlBalance t ≤ cap := by
  cases s <;> cases e <;> simp only [publicStep] at ok <;>
    (try split at ok) <;> cases ok <;> assumption

private theorem replay_preserves_capacity {view : Nat → Nat} {cap : Nat} {s t : Control}
    (w : List Event) (fits : controlBalance s ≤ cap)
    (ok : replay (publicStep view cap) s w = some t) : controlBalance t ≤ cap := by
  induction w generalizing s with
  | nil => cases ok; exact fits
  | cons e rest ih =>
    cases step : publicStep view cap s e with
    | none => simp [replay, step] at ok
    | some u =>
      exact ih (step_preserves_capacity fits step) (by simpa [replay, step] using ok)

/-- Checking credits locally suffices for boundedness of every reachable ledger. -/
theorem history_preserves_capacity {view : Nat → Nat} {cap : Nat} {s t : Ledger} {rs : List Receipt}
    (path : History view cap s rs t) : s.balance ≤ cap → t.balance ≤ cap := by
  induction path with
  | nil => exact id
  | cons first _ ih =>
    intro fits
    exact ih (replay_preserves_capacity _ (s := .ready _) (t := .finished _) fits first.2.1)

theorem spent_persists {view : Nat → Nat} {cap n : Nat} {s t : Ledger} {rs : List Receipt}
    (path : History view cap s rs t) : n ∈ s.spent → n ∈ t.spent := by
  induction path with
  | nil => exact id
  | cons commit _ ih =>
    intro used
    apply ih
    rw [commit.2.2]
    exact List.mem_cons_of_mem _ used

theorem no_second_spend {view : Nat → Nat} {cap : Nat} {s a b c : Ledger}
    {r r' : Receipt} {rs : List Receipt} (same : r.nullifier = r'.nullifier)
    (first : Commits view cap s r a) (between : History view cap a rs b) :
    ¬ Commits view cap b r' c := by
  intro second
  apply second.1
  rw [← same]
  apply spent_persists between
  rw [first.2.2]
  exact List.mem_cons_self

def creditPost (s : Ledger) (n amount : Nat) : Ledger :=
  ⟨s.balance + amount, n :: s.spent⟩

theorem credit_replay (view : Nat → Nat) (cap n amount b : Nat) :
    replay (publicStep view cap) (.ready b) (credit n amount).word =
      (if b + amount ≤ cap then some (.finished (b + amount)) else none) := by
  by_cases fits : b + amount ≤ cap <;> simp [credit, replay, publicStep, fits]

theorem credit_commits (view : Nat → Nat) {cap n amount : Nat} {s : Ledger}
    (fresh : n ∉ s.spent) (fits : s.balance + amount ≤ cap) :
    Commits view cap s (credit n amount) (creditPost s n amount) :=
  ⟨fresh, by simp [credit_replay, creditPost, fits], rfl⟩

/-! ## The private side of a promoted native transfer

The root destination and requested amount are fixed inputs. The grant is the
effective native actor authorization. Its provenance is a separate obligation.
The public recipient is declared, so the credit is delivered in this execution.
-/
inductive DebitState where
  | holding (funds : Nat) | awaitingClose (remaining : Nat) | paid (remaining : Nat)

inductive DebitEdge (authorized : Bool) (requested : Nat) : DebitState → Event → DebitState → Prop where
  | send {funds} : authorized = true → requested ≤ funds →
      DebitEdge authorized requested (.holding funds) (.credit requested) (.awaitingClose (funds - requested))
  | close {remaining} :
      DebitEdge authorized requested (.awaitingClose remaining) .endPublic (.paid remaining)

def privateDebit (authorized : Bool) (requested : Nat) : Machine Event DebitState where
  internal := fun _ _ => False
  shared := DebitEdge authorized requested

private theorem debit_path_iff {authorized : Bool} {requested funds remaining : Nat} {w : List Event} :
    Path (privateDebit authorized requested) (.holding funds) w (.paid remaining) ↔
    authorized = true ∧ requested ≤ funds ∧
    w = [.credit requested, .endPublic] ∧ remaining = funds - requested := by
  constructor
  · intro run
    cases run with
    | finish localSteps => cases noInternal localSteps
    | event localSteps first tail =>
      cases noInternal localSteps
      cases first with
      | send grant funded =>
        cases tail with
        | finish localSteps => cases noInternal localSteps
        | event localSteps close rest =>
          cases noInternal localSteps
          cases close
          cases rest with
          | finish localSteps =>
            cases noInternal localSteps
            exact ⟨grant, funded, rfl, rfl⟩
          | event localSteps extra _ =>
            cases noInternal localSteps
            cases extra
  · rintro ⟨grant, funded, rfl, rfl⟩
    exact .event .done (.send grant funded) (.event .done .close (.finish .done))

def debitFinished : DebitState → Prop
  | .paid _ => True
  | _ => False

private theorem debit_offers {authorized : Bool} {requested funds : Nat} {w : List Event} :
    Offers (privateDebit authorized requested) debitFinished (.holding funds) w ↔
    authorized = true ∧ requested ≤ funds ∧ w = [.credit requested, .endPublic] := by
  constructor
  · rintro ⟨last, path, finished⟩
    cases last with
    | holding _ => exact False.elim finished
    | awaitingClose _ => exact False.elim finished
    | paid _ =>
      obtain ⟨grant, funded, word, _⟩ := debit_path_iff.mp path
      exact ⟨grant, funded, word⟩
  · rintro ⟨grant, funded, word⟩
    exact ⟨.paid (funds - requested), debit_path_iff.mpr ⟨grant, funded, word, rfl⟩, trivial⟩

theorem funded_transfer (view : Nat → Nat) {cap n amount funds : Nat} {s : Ledger}
    (funded : amount ≤ funds) (fresh : n ∉ s.spent) (fits : s.balance + amount ≤ cap) :
    Joint (privateDebit true amount) (deterministic (publicStep view cap))
      (.holding funds) (.ready s.balance) (credit n amount).word
      (.paid (funds - amount)) (.finished (s.balance + amount)) ∧
    Commits view cap s (credit n amount) (creditPost s n amount) :=
  let paid := credit_commits view fresh fits
  ⟨commit_has_joint_execution (debit_path_iff.mpr ⟨rfl, funded, rfl, rfl⟩) paid, paid⟩

theorem transfer_conservation {view : Nat → Nat} {grant : Bool}
    {cap requested n sent funds balance senderAfter recipientAfter : Nat}
    (whole : Joint (privateDebit grant requested) (deterministic (publicStep view cap))
      (.holding funds) (.ready balance) (credit n sent).word (.paid senderAfter) (.finished recipientAfter)) :
    grant = true ∧ sent = requested ∧ senderAfter + recipientAfter = funds + balance := by
  obtain ⟨priv, pub⟩ := project whole
  obtain ⟨authorized, enough, word, remaining⟩ := debit_path_iff.mp priv
  have amount : sent = requested := by simpa [credit] using word
  have received : balance + sent = recipientAfter := by
    have applied := (replay_iff_path _).mpr pub
    rw [credit_replay] at applied
    split at applied <;> simp_all
  exact ⟨authorized, amount, by omega⟩

/-- For a fixed authorized transfer, changing an adequately funded private
    balance preserves every possible observation of the word and public endpoint. -/
theorem funded_balance_noninterference {L : Type} (u : Machine Event L)
    {amount a b : Nat} (fundedA : amount ≤ a) (fundedB : amount ≤ b)
    {l l' : L} {w : List Event} :
    Seen (privateDebit true amount) u debitFinished (.holding a) l w l' ↔
    Seen (privateDebit true amount) u debitFinished (.holding b) l w l' := by
  apply same_observations
  intro word
  simp only [debit_offers, fundedA, fundedB]

/-- A participant who knows the request and can observe completion can distinguish
    a fundable request from an unfundable one in this model. -/
theorem affordability_observable :
    Seen (privateDebit true 2) (deterministic (publicStep id 2)) debitFinished
      (.holding 2) (.ready 0) (credit 0 2).word (.finished 2) ∧
    ¬ Seen (privateDebit true 2) (deterministic (publicStep id 2)) debitFinished
      (.holding 1) (.ready 0) (credit 0 2).word (.finished 2) := by
  constructor
  · exact ⟨.paid 0, (funded_transfer id (s := ⟨0, []⟩) (cap := 2) (by decide) (by decide) (by decide)).1, trivial⟩
  · rintro ⟨_, joint, finished⟩
    have offered := debit_offers.mp ⟨_, (project joint).1, finished⟩
    have impossible : 2 ≤ 1 := offered.2.1
    omega

/-- Projection used for the diamond. The order of public observations and of
    appends to the commitment tree is observable outside this projection. -/
def SameEffects (a b : Ledger) : Prop :=
  a.balance = b.balance ∧ ∀ n, n ∈ a.spent ↔ n ∈ b.spent

theorem credit_diamond (view : Nat → Nat) {cap n m x y : Nat} {s : Ledger}
    (freshN : n ∉ s.spent) (freshM : m ∉ s.spent) (different : n ≠ m)
    (fits : s.balance + x + y ≤ cap) :
    ∃ a b, History view cap s [credit n x, credit m y] a ∧
           History view cap s [credit m y, credit n x] b ∧ SameEffects a b := by
  refine ⟨creditPost (creditPost s n x) m y, creditPost (creditPost s m y) n x, ?_, ?_, ?_⟩
  · apply History.cons (credit_commits view freshN (by omega))
    apply History.cons (credit_commits view (by simp [creditPost, Ne.symm different, freshM]) fits)
    exact .nil
  · apply History.cons (credit_commits view freshM (by omega))
    apply History.cons (credit_commits view (by simp [creditPost, different, freshN]) (by
      change s.balance + y + x ≤ cap
      omega))
    exact .nil
  · constructor
    · change s.balance + x + y = s.balance + y + x
      omega
    · intro k
      simp [creditPost, or_left_comm]

/-- The two credits from the release state-machine fixture, with fresh symbolic
    identifiers 0 and 1 for the two private inputs. -/
theorem release_credit_trace :
    Commits id (2^128 - 1) ⟨400, []⟩ (credit 0 37) ⟨437, [0]⟩ ∧
    Commits id (2^128 - 1) ⟨437, [0]⟩ (credit 1 11) ⟨448, [1, 0]⟩ :=
  ⟨⟨by decide, rfl, rfl⟩, ⟨by decide, rfl, rfl⟩⟩

theorem read_replay (view : Nat → Nat) (cap n guess b : Nat) :
    replay (publicStep view cap) (.ready b) (readAt n guess).word =
      (if guess = view b then some (.finished b) else none) := by
  by_cases guard : guess = view b <;> simp [readAt, replay, publicStep, guard]

theorem read_requires {view : Nat → Nat} {cap n guess : Nat} {s t : Ledger}
    (commit : Commits view cap s (readAt n guess) t) : guess = view s.balance :=
  Decidable.byContradiction fun differ => by simpa [read_replay, differ] using commit.2.1

/-- Exact characterization of which live balances can complete a prepared read. -/
theorem read_reuse_iff (view : Nat → Nat) {cap n old : Nat} {s : Ledger}
    (fresh : n ∉ s.spent) :
    (∃ t, Commits view cap s (readAt n (view old)) t) ↔ view old = view s.balance := by
  constructor
  · rintro ⟨_, ok⟩
    exact read_requires ok
  · intro same
    refine ⟨⟨s.balance, n :: s.spent⟩, fresh, ?_, rfl⟩
    rw [read_replay, if_pos same]

/-- One reply interface admits every reuse admitted by another exactly when
    it agrees on every pair of balances the other interface identifies. -/
theorem reuse_inclusion_iff (first second : Nat → Nat) :
    (∀ (cap n old : Nat) (s : Ledger), n ∉ s.spent →
      (∃ t, Commits first cap s (readAt n (first old)) t) →
      (∃ t, Commits second cap s (readAt n (second old)) t)) ↔
    (∀ a b, first a = first b → second a = second b) := by
  constructor
  · intro reuse a b same
    let live : Ledger := ⟨b, []⟩
    have fresh : 0 ∉ live.spent := by simp [live]
    have before := (read_reuse_iff first (cap := b) (old := a) fresh).mpr same
    exact (read_reuse_iff second (old := a) fresh).mp (reuse b 0 a live fresh before)
  · intro compatible cap n old s fresh before
    apply (read_reuse_iff second fresh).mpr
    exact compatible old s.balance ((read_reuse_iff first fresh).mp before)

/-- Both actions can start at balance 4. Reading before crediting succeeds.
    Crediting first makes the old exact read impossible at every endpoint. -/
theorem exact_read_order_matters :
    Commits id 10 ⟨4, []⟩ (readAt 0 4) ⟨4, [0]⟩ ∧
    Commits id 10 ⟨4, [0]⟩ (credit 1 1) ⟨5, [1, 0]⟩ ∧
    Commits id 10 ⟨4, []⟩ (credit 1 1) ⟨5, [1]⟩ ∧
    ¬ ∃ t, Commits id 10 ⟨5, [1]⟩ (readAt 0 4) t := by
  refine ⟨⟨by decide, rfl, rfl⟩, ⟨by decide, rfl, rfl⟩,
          ⟨by decide, rfl, rfl⟩, ?_⟩
  rintro ⟨_, ok⟩
  have impossible : 4 = 5 := read_requires ok
  contradiction

/-! ## A counterfactual interface

Suppose a public handler replies only whether a balance meets a threshold.
The caller relies on that predicate. This makes a different promise to the
caller than an exact read.
-/
def threshold (k b : Nat) : Nat := if k ≤ b then 1 else 0

theorem true_threshold_survives_credit {cap k old delta n : Nat} {used : List Nat}
    (above : k ≤ old) (fresh : n ∉ used) :
    ∃ t, Commits (threshold k) cap ⟨old + delta, used⟩ (readAt n (threshold k old)) t := by
  apply (read_reuse_iff (threshold k) fresh).mpr
  change threshold k old = threshold k (old + delta)
  simp [threshold, above, show k ≤ old + delta by omega]

theorem changed_threshold_refused :
    ¬ ∃ t, Commits (threshold 3) 10 ⟨3, []⟩ (readAt 0 (threshold 3 2)) t := by
  rintro ⟨_, ok⟩
  have impossible : (0 : Nat) = 1 := read_requires ok
  contradiction

theorem threshold_loses_exact_balance :
    ¬ ∃ recover : Nat → Nat, ∀ b, recover (threshold 3 b) = b := by
  rintro ⟨recover, correct⟩
  have atFour : recover 1 = 4 := correct 4
  have atFive : recover 1 = 5 := correct 5
  omega

/-! ## What a public observer learns from a deshielded credit -/
def disclosedAmount : List Event → Option Nat
  | .credit n :: _ => some n
  | _ => none

theorem distinct_credit_amounts_visible (view : Nat → Nat) {cap n x y : Nat} {s : Ledger}
    (fresh : n ∉ s.spent) (fitsX : s.balance + x ≤ cap) (fitsY : s.balance + y ≤ cap)
    (distinct : x ≠ y) :
    Commits view cap s (credit n x) (creditPost s n x) ∧
    Commits view cap s (credit n y) (creditPost s n y) ∧
    disclosedAmount (credit n x).word ≠ disclosedAmount (credit n y).word :=
  ⟨credit_commits view fresh fitsX, credit_commits view fresh fitsY,
   fun equal => distinct (Option.some.inj equal)⟩

/-! ## An individual actor as a coalgebra

At a fixed actor identity and program image, one activation takes a delivered
input. A success yields an outgoing response and a successor state. A rejection
ends this interaction. Delivery, promotion and transaction commit belong to
the executor. The observations below are at the handler interface.
-/
namespace Actor

structure Id where
  account : Nat
  program : Nat
  deriving DecidableEq, Repr

def nativeId (account : Nat) : Id := ⟨account, 0⟩

structure Context where
  sender : Option Id
  grants : List Id

inductive Message (cap : Nat) where
  | transfer (recipient : Nat) (amount : Fin (cap + 1))
  | credit (amount : Fin (cap + 1))
  | readBalance

abbrev Input (cap : Nat) := Context × Message cap

inductive Response where
  | quiet
  | asyncCredit (recipient : Id) (amount : Nat)
  | syncReply (recipient : Id) (value : Nat) (returnsRecipientGrant : Bool)
  deriving DecidableEq, Repr

inductive Rejection where
  | unauthorized | insufficient | foreignCredit | overflow | noCaller
  deriving DecidableEq, Repr

/-- Typed native messages and canonical balances. The release read uses 'id'.
    Only the native program's possible responses are needed for this instance. -/
def native (cap account : Nat) (view : Nat → Nat) : Coalgebra (Input cap) Response Rejection Nat :=
  fun balance (ctx, msg) =>
    match msg with
    | .transfer to amount =>
      if nativeId account ∉ ctx.grants then .error .unauthorized
      else if amount.val ≤ balance then .ok (.asyncCredit (nativeId to) amount.val, balance - amount.val)
      else .error .insufficient
    | .credit amount =>
      if !ctx.sender.any (fun actor => actor.program == (nativeId account).program) then .error .foreignCredit
      else if balance + amount.val ≤ cap then .ok (.quiet, balance + amount.val)
      else .error .overflow
    | .readBalance =>
      match ctx.sender with
      | none => .error .noCaller
      | some caller => .ok (.syncReply caller (view balance) (decide (caller ∈ ctx.grants)), balance)

/-- Each experiment on this interface supplies only a read, with the given caller and grants. -/
def reads (cap account : Nat) (view : Nat → Nat) : Coalgebra Context Response Rejection Nat :=
  fun balance ctx => native cap account view balance (ctx, .readBalance)

theorem read_bisimilar_iff (cap account : Nat) (view : Nat → Nat) (a b : Nat) :
    Bisimilar (reads cap account view) (reads cap account view) a b ↔ view a = view b := by
  constructor
  · intro equivalent
    have reply := (bisimilar_iff_observations.mp equivalent) [⟨some (nativeId account), []⟩]
    simpa [observe, reads, native] using reply
  · intro same
    refine ⟨fun x y => view x = view y, ?_, same⟩
    intro x y eq ctx
    cases ctx with
    | mk sender grants => cases sender <;> simp [Match, reads, native, eq]

def authorizedTransfer {cap : Nat} (account recipient : Nat) (amount : Fin (cap + 1)) : Input cap :=
  (⟨none, [nativeId account]⟩, .transfer recipient amount)

private theorem transfer_separates (cap account recipient : Nat) (view : Nat → Nat) (ctx : Context)
    (held : nativeId account ∈ ctx.grants) {low high : Nat} (different : low < high) (bounded : high ≤ cap) :
    let i : Input cap := (ctx, .transfer recipient ⟨high, by omega⟩)
    observe (native cap account view) low [i] ≠ observe (native cap account view) high [i] := by
  simp [observe, native, held, show ¬ high ≤ low by omega]

theorem authorized_transfer_distinguishes (cap account recipient : Nat) (view : Nat → Nat)
    {low high : Nat} (different : low < high) (bounded : high ≤ cap) :
    let i := authorizedTransfer (cap := cap) account recipient ⟨high, by omega⟩
    observe (native cap account view) low [i] ≠ observe (native cap account view) high [i] :=
  transfer_separates cap account recipient view ⟨none, [nativeId account]⟩ (by simp) different bounded

private theorem equal_of_transfer_tests (cap account : Nat) (view : Nat → Nat) (ctx : Context)
    (held : nativeId account ∈ ctx.grants) {a b : Nat} (aFits : a ≤ cap) (bFits : b ≤ cap)
    (same : ∀ amount : Fin (cap + 1),
      let i : Input cap := (ctx, .transfer (account + 1) amount)
      observe (native cap account view) a [i] = observe (native cap account view) b [i]) : a = b := by
  by_cases lt : a < b
  · exact False.elim (transfer_separates cap account (account + 1) view ctx held lt bFits (same _))
  · by_cases gt : b < a
    · exact False.elim (transfer_separates cap account (account + 1) view ctx held gt aFits (same _).symm)
    · omega

/-- A caller allowed every typed input, including authorized transfers, can
    distinguish unequal valid balances for every choice of read reply. -/
theorem full_bisimilar_iff (cap account : Nat) (view : Nat → Nat) {a b : Nat}
    (aFits : a ≤ cap) (bFits : b ≤ cap) :
    Bisimilar (native cap account view) (native cap account view) a b ↔ a = b := by
  constructor
  · intro equivalent
    have words := bisimilar_iff_observations.mp equivalent
    exact equal_of_transfer_tests cap account view ⟨none, [nativeId account]⟩ (by simp)
      aFits bFits (fun amount => words [authorizedTransfer account (account + 1) amount])
  · rintro rfl
    exact bisimilar_iff_observations.mpr (fun _ => rfl)

theorem threshold_depends_on_interface :
    Bisimilar (reads 10 0 (threshold 3)) (reads 10 0 (threshold 3)) 4 5 ∧
    ¬ Bisimilar (native 10 0 (threshold 3)) (native 10 0 (threshold 3)) 4 5 := by
  constructor
  · exact (read_bisimilar_iff ..).mpr (by decide)
  · intro eq
    have impossible : 4 = 5 := (full_bisimilar_iff 10 0 (threshold 3) (by decide) (by decide)).mp eq
    contradiction

/-- Replay checks live capacity. The native handler also authenticates the sender
    as another actor of its own program, which the boundary projection fixes. -/
theorem native_credit_iff_replay (cap account : Nat) (view : Nat → Nat) (ctx : Context)
    {balance next n : Nat} {amount : Fin (cap + 1)} :
    native cap account view balance (ctx, .credit amount) = .ok (.quiet, next) ↔
    ctx.sender.any (fun actor => actor.program == (nativeId account).program) = true ∧
    replay (publicStep view cap) (.ready balance) (LEE.credit n amount.val).word = some (.finished next) := by
  by_cases origin : ctx.sender.any (fun actor => actor.program == (nativeId account).program) = true <;>
    by_cases fits : balance + amount.val ≤ cap <;> simp [native, origin, credit_replay, fits]

theorem credit_agrees_with_replay (cap account : Nat) (view : Nat → Nat) (ctx : Context)
    {balance next n : Nat} {amount : Fin (cap + 1)}
    (accepted : native cap account view balance (ctx, .credit amount) = .ok (.quiet, next)) :
    replay (publicStep view cap) (.ready balance) (LEE.credit n amount.val).word = some (.finished next) :=
  ((native_credit_iff_replay cap account view ctx).mp accepted).2

/-! ## Substitution in an adaptive calling context

A wrapper has its own local state. One activation may issue a well-founded
sequence of calls to a single inner actor. Each next input can depend on the
last response. An error ends the activation. The wrapper's observations and
later state depend only on its inputs and the responses it receives.
-/
section Wrappers
variable {I O E S T J V W A : Type}

inductive Calls (I O A : Type) where
  | done (answer : A)
  | ask (input : I) (continueWith : O → Calls I O A)

def Calls.run (c : Coalgebra I O E S) (s : S) : Calls I O A → Except E (A × S)
  | .done answer => .ok (answer, s)
  | .ask i next =>
    match c s i with
    | .error e => .error e
    | .ok (o, s') => (next o).run c s'

private theorem run_related {c : Coalgebra I O E S} {d : Coalgebra I O E T} {R : S → T → Prop}
    (step : Bisimulation c d R) (calls : Calls I O A) {s : S} {t : T} (related : R s t) :
    Match R (calls.run c s) (calls.run d t) := by
  induction calls generalizing s t with
  | done answer => exact ⟨rfl, related⟩
  | ask i next ih =>
    have matched := step s t related i
    cases hc : c s i with
    | error e => cases hd : d t i <;> simp_all [Calls.run, Match]
    | ok left =>
      obtain ⟨o, s'⟩ := left
      cases hd : d t i with
      | error e => simp [hc, hd, Match] at matched
      | ok right =>
        obtain ⟨o', t'⟩ := right
        obtain ⟨rfl, again⟩ : o = o' ∧ R s' t' := by simpa [hc, hd, Match] using matched
        simpa [Calls.run, hc, hd] using ih _ again

def wrap (plan : W → J → Calls I O (V × W)) (c : Coalgebra I O E S) :
    Coalgebra J V E (W × S) := fun (w, s) j =>
  match (plan w j).run c s with
  | .error e => .error e
  | .ok ((v, w'), s') => .ok (v, w', s')

theorem wrapper_congruence {c : Coalgebra I O E S} {d : Coalgebra I O E T}
    (plan : W → J → Calls I O (V × W)) {s : S} {t : T} (w : W)
    (equivalent : Bisimilar c d s t) : Bisimilar (wrap plan c) (wrap plan d) (w, s) (w, t) := by
  obtain ⟨R, step, related⟩ := equivalent
  refine ⟨fun a b => a.1 = b.1 ∧ R a.2 b.2, ?_, rfl, related⟩
  rintro ⟨u, a⟩ ⟨v, b⟩ ⟨rfl, same⟩ input
  have matched := run_related step (plan u input) same
  cases hc : (plan u input).run c a with
  | error e => cases hd : (plan u input).run d b <;> simp_all [wrap, Match]
  | ok left =>
    obtain ⟨⟨x, next⟩, a'⟩ := left
    cases hd : (plan u input).run d b with
    | error e => simp [hc, hd, Match] at matched
    | ok right =>
      obtain ⟨⟨y, next'⟩, b'⟩ := right
      simpa [wrap, hc, hd, Match, and_assoc] using matched
end Wrappers

/-! ## Explicit grant forwarding

A frame records the receiver and its effective input context. Hops use canonical
actor IDs and carry no PDA seeds. A sync send must be able to attach every grant
it requests. A promoted async send delivers an empty grant set even in the same
execution. A route follows one chain of such deliveries.
-/
structure Frame where
  receiver : Id
  ctx : Context

inductive Hop where
  | sync (to : Id) (attached : List Id)
  | promoted (to : Id)

def route (start : Frame) : List Hop → Option Frame
  | [] => some start
  | .sync to attached :: rest =>
    if attached.all (fun g => decide (g ∈ start.ctx.grants)) then
      route ⟨to, some start.receiver, attached⟩ rest
    else none
  | .promoted to :: rest => route ⟨to, some start.receiver, []⟩ rest

/-- A grant is explicitly attached at every hop, with no async cut. -/
def carriedThroughout (g : Id) : List Hop → Prop
  | [] => True
  | .sync _ attached :: rest => g ∈ attached ∧ carriedThroughout g rest
  | .promoted _ :: _ => False

theorem routed_grant_iff {start finish : Frame} {hops : List Hop}
    (ok : route start hops = some finish) (g : Id) :
    g ∈ finish.ctx.grants ↔ g ∈ start.ctx.grants ∧ carriedThroughout g hops := by
  induction hops generalizing start with
  | nil =>
    cases Option.some.inj ok
    simp [carriedThroughout]
  | cons hop rest ih =>
    cases hop with
    | sync to attached =>
      by_cases held : attached.all (fun x => decide (x ∈ start.ctx.grants)) = true
      · have valid : ∀ x ∈ attached, x ∈ start.ctx.grants := by simpa using held
        have tail : route ⟨to, some start.receiver, attached⟩ rest = some finish := by
          simpa [route, held] using ok
        rw [ih tail]
        exact ⟨fun ⟨present, more⟩ => ⟨valid g present, present, more⟩, fun h => h.2⟩
      · simp [route, held] at ok
    | promoted to =>
      have tail : route ⟨to, some start.receiver, []⟩ rest = some finish := ok
      rw [ih tail]
      simp [carriedThroughout]

/-- The caller may choose every native message at this endpoint. The executor
    supplies the effective sender and grants for the path. -/
def atContext (cap account : Nat) (view : Nat → Nat) (ctx : Context) :
    Coalgebra (Message cap) Response Rejection Nat := fun balance msg =>
  native cap account view balance (ctx, msg)

private theorem context_bisimilar_iff (cap account : Nat) (view : Nat → Nat) (caller : Id) (grants : List Id)
    (foreign : caller.program ≠ (nativeId account).program) {a b : Nat} (aFits : a ≤ cap) (bFits : b ≤ cap) :
    let endpoint := atContext cap account view ⟨some caller, grants⟩
    Bisimilar endpoint endpoint a b ↔ view a = view b ∧ (nativeId account ∈ grants → a = b) := by
  dsimp only
  constructor
  · intro equivalent
    have words := bisimilar_iff_observations.mp equivalent
    have reply := words [.readBalance]
    refine ⟨by simpa [observe, atContext, native] using reply, ?_⟩
    intro held
    apply equal_of_transfer_tests cap account view ⟨some caller, grants⟩ held aFits bFits
    intro amount
    exact words [.transfer (account + 1) amount]
  · rintro ⟨same, ifHeld⟩
    by_cases held : nativeId account ∈ grants
    · cases ifHeld held
      exact bisimilar_iff_observations.mpr fun _ => rfl
    · refine ⟨fun x y => view x = view y, ?_, same⟩
      intro x y related msg
      cases msg <;> simp [atContext, native, Match, held, foreign, related]

theorem routed_bisimilar_iff (cap account : Nat) (view : Nat → Nat)
    {start : Frame} {hops : List Hop} {caller : Id} {grants : List Id}
    (arrived : route start hops = some ⟨nativeId account, some caller, grants⟩)
    (foreign : caller.program ≠ (nativeId account).program) {a b : Nat}
    (aFits : a ≤ cap) (bFits : b ≤ cap) :
    let endpoint := atContext cap account view ⟨some caller, grants⟩
    Bisimilar endpoint endpoint a b ↔
      view a = view b ∧
      ((nativeId account ∈ start.ctx.grants ∧ carriedThroughout (nativeId account) hops) → a = b) := by
  have held := routed_grant_iff arrived (nativeId account)
  change nativeId account ∈ grants ↔ _ at held
  simpa only [← held] using context_bisimilar_iff cap account view caller grants foreign aFits bFits

/-- A caller may choose a legal path on each delivery. Every endpoint is fixed
    independently of the hidden balance. A wrapper can choose its path from earlier responses. -/
def viaRoutes {P : Type} (cap account : Nat) (view : Nat → Nat)
    (callers : P → Id) (grants : P → List Id) : Coalgebra (P × Message cap) Response Rejection Nat :=
  fun balance (p, msg) => atContext cap account view ⟨some (callers p), grants p⟩ balance msg

private theorem viaRoutes_bisimilar_iff {P : Type} (one : P) (cap account : Nat) (view : Nat → Nat)
    (callers : P → Id) (grants : P → List Id) (foreign : ∀ p, (callers p).program ≠ (nativeId account).program)
    {a b : Nat} (aFits : a ≤ cap) (bFits : b ≤ cap) :
    let c := viaRoutes cap account view callers grants
    Bisimilar c c a b ↔ view a = view b ∧ ((∃ p, nativeId account ∈ grants p) → a = b) := by
  dsimp only
  constructor
  · rintro ⟨R, matched, related⟩
    have atPath (p : P) := (context_bisimilar_iff cap account view
      (callers p) (grants p) (foreign p) aFits bFits).mp
      ⟨R, fun x y same msg => matched x y same (p, msg), related⟩
    exact ⟨(atPath one).1, fun ⟨p, carried⟩ => (atPath p).2 carried⟩
  · rintro ⟨same, ifHeld⟩
    by_cases eq : a = b
    · cases eq
      exact bisimilar_iff_observations.mpr fun _ => rfl
    · refine ⟨fun x y => view x = view y, ?_, same⟩
      rintro x y related ⟨p, msg⟩
      have absent : nativeId account ∉ grants p := fun held =>
        eq (ifHeld ⟨p, held⟩)
      cases msg <;> simp [viaRoutes, atContext, native, Match, absent, foreign p, related]

theorem route_family_bisimilar_iff {P : Type} (one : P) (cap account : Nat) (view : Nat → Nat)
    (start : Frame) (paths : P → List Hop) (callers : P → Id) (grants : P → List Id)
    (arrives : ∀ p, route start (paths p) = some ⟨nativeId account, some (callers p), grants p⟩)
    (foreign : ∀ p, (callers p).program ≠ (nativeId account).program)
    {a b : Nat} (aFits : a ≤ cap) (bFits : b ≤ cap) :
    let c := viaRoutes cap account view callers grants
    Bisimilar c c a b ↔ view a = view b ∧
      ((∃ p, nativeId account ∈ start.ctx.grants ∧ carriedThroughout (nativeId account) (paths p)) → a = b) := by
  have held (p : P) : nativeId account ∈ grants p ↔
      nativeId account ∈ start.ctx.grants ∧ carriedThroughout (nativeId account) (paths p) :=
    routed_grant_iff (arrives p) _
  simpa only [← held] using viaRoutes_bisimilar_iff one cap account view callers grants foreign aFits bFits

theorem routed_transfer_origin (cap account : Nat) (view : Nat → Nat)
    {start finish : Frame} {hops : List Hop} (arrived : route start hops = some finish)
    (target : finish.receiver = nativeId account) {balance recipient next : Nat}
    {amount : Fin (cap + 1)} {out : Response}
    (accepted : native cap account view balance (finish.ctx, .transfer recipient amount) = .ok (out, next)) :
    finish.receiver ∈ start.ctx.grants ∧ carriedThroughout finish.receiver hops := by
  apply (routed_grant_iff arrived finish.receiver).mp
  rw [target]
  apply Decidable.byContradiction
  intro absent
  simp [native, absent] at accepted

/-- The router has its own identity. Both balances have the same threshold reply.
    A transfer tests them only on the route that actually delivers the target's grant. -/
theorem two_hop_forwarding_example :
    let target := nativeId 0
    let router : Id := ⟨8, 2⟩
    let root : Frame := ⟨⟨7, 1⟩, none, [target]⟩
    let probe := fun (first : Hop) (pass : List Id) (balance : Nat) =>
      (route root [first, .sync target pass]).map fun leaf =>
        observe (atContext 10 leaf.receiver.account (threshold 3) leaf.ctx) balance
          [.transfer 1 ⟨5, by decide⟩]
    probe (.sync router [target]) [] 4 = some [.error .unauthorized] ∧
    probe (.sync router [target]) [] 5 = some [.error .unauthorized] ∧
    probe (.sync router [target]) [target] 4 = some [.error .insufficient] ∧
    probe (.sync router [target]) [target] 5 = some [.ok (.asyncCredit (nativeId 1) 5)] ∧
    probe (.sync router []) [target] 5 = none ∧
    probe (.promoted router) [target] 5 = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Grant origins on an execution path

The world fixes a consistent interpretation of verified openings and the family
bindings of an admitted execution. Each path separately tracks which openings
are registered so far. Account and program identifiers have an abstract order.
-/
namespace Authority

structure World where
  account : Nat → Nat
  fixed : ∀ a, account (account a) = account a
  privateAccount : Nat → Bool
  aliasPrivate : ∀ a, account a ≠ a → privateAccount (account a) = true
  publicActor : Id → Bool
  publicPlacement : ∀ g, publicActor g = true → privateAccount (account g.account) = false
  publicPda : Nat → Nat → Nat
  privateBinding : Nat → Option (Nat × Nat)
  family : Nat → Nat → Option Nat
  prebound : ∀ a issuer seed, privateBinding a = some (issuer, seed) →
    privateAccount a = true ∧ family issuer seed = some a
  separate : ∀ g a issuer seed, privateBinding a = some (issuer, seed) →
    publicActor g = true → g.account ≠ publicPda issuer seed

def World.canon (w : World) (g : Id) : Id := ⟨w.account g.account, g.program⟩

@[simp] private theorem canon_twice (w : World) (g : Id) : w.canon (w.canon g) = w.canon g := by
  simp [World.canon, w.fixed]

def known (w : World) (opened : List Nat) (a : Nat) : Bool :=
  decide (w.account a = a ∨ a ∈ opened)

/-- A fresh presentation is certified to open to the same account. -/
structure Presentation (w : World) where
  address : Id → Nat
  opens : ∀ g, w.account (address g) = w.account g.account

structure Position where
  reached : Id
  ctx : Context
  opened : List Nat

-- A public receiver's own account has no aliases. For either placement this
-- puts its own grants under the exact receiver used by the native debit guard.
def receiveAs (w : World) (to g : Id) : Id :=
  if w.account g.account = w.account to.account then w.canon g else g

theorem public_receiveAs (w : World) (to g : Id) (publicTo : w.publicActor to = true) :
    receiveAs w to g = g := by
  have pub := w.publicPlacement to publicTo
  unfold receiveAs
  split
  · rename_i same
    have fixed : w.account g.account = g.account := Decidable.byContradiction fun diff => by
      have priv := w.aliasPrivate g.account diff
      simp [same, pub] at priv
    cases g
    simp_all [World.canon]
  · rfl

-- Executable finite sets in identifier order also determine which held spelling
-- Rust's ordered-set search selects when several presentations match.
private def insertSorted {α : Type} [DecidableEq α] (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | h :: t => if a = h then h :: t else if le a h then a :: h :: t else h :: insertSorted le a t

private def sorted {α : Type} [DecidableEq α] (le : α → α → Bool) : List α → List α
  | [] => []
  | h :: t => insertSorted le h (sorted le t)

private theorem mem_insertSorted {α : Type} [DecidableEq α] (le : α → α → Bool) (a b : α) (xs : List α) :
    a ∈ insertSorted le b xs ↔ a = b ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons h t ih =>
    by_cases eq : b = h
    · subst b; simp [insertSorted]
    · cases order : le b h <;> simp [insertSorted, eq, order, ih, or_left_comm]

@[simp] private theorem mem_sorted {α : Type} [DecidableEq α] {le : α → α → Bool} {a : α} {xs : List α} :
    a ∈ sorted le xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [sorted, mem_insertSorted, ih]

private def admittedName (w : World) (opened : List Nat) (to : Id) :=
  known w opened to.account && (w.publicActor to || w.privateAccount (w.account to.account))

def receive (w : World) (to : Id) (from_ : Option Id) (opened : List Nat) (raw : List Id) :
    Position :=
  let effective := sorted (fun a b : Id => decide (a.account < b.account ∨
    (a.account = b.account ∧ a.program ≤ b.program))) (raw.map (receiveAs w to))
  ⟨to, ⟨from_, effective⟩, opened⟩

def represents (w : World) (grants : List Id) (g : Id) : Prop :=
  ∃ h ∈ grants, w.canon h = g

private theorem represents_append (w : World) (xs ys : List Id) (g : Id) :
    represents w (xs ++ ys) g ↔ represents w xs g ∨ represents w ys g := by
  constructor
  · rintro ⟨a, mem, same⟩
    exact (List.mem_append.mp mem).elim (fun l => .inl ⟨a, l, same⟩) (fun r => .inr ⟨a, r, same⟩)
  · rintro (⟨a, mem, same⟩ | ⟨a, mem, same⟩)
    · exact ⟨a, List.mem_append.mpr (.inl mem), same⟩
    · exact ⟨a, List.mem_append.mpr (.inr mem), same⟩

@[simp] private theorem represents_cons (w : World) (a : Id) (xs : List Id) (g : Id) :
    represents w (a :: xs) g ↔ w.canon a = g ∨ represents w xs g := by
  constructor
  · rintro ⟨h, mem, same⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inl same
    · exact .inr ⟨h, rest, same⟩
  · rintro (same | ⟨h, mem, same⟩)
    · exact ⟨a, by simp, same⟩
    · exact ⟨h, List.mem_cons_of_mem _ mem, same⟩

private theorem receive_represents (w : World) (to : Id) (from_ : Option Id) (opened : List Nat)
    (raw : List Id) (g : Id) :
    represents w (receive w to from_ opened raw).ctx.grants g ↔ represents w raw g := by
  have norm (h : Id) : w.canon (receiveAs w to h) = w.canon h := by
    unfold receiveAs
    split <;> simp
  simp only [represents, receive, mem_sorted]
  constructor
  · rintro ⟨h, mem, eq⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    exact ⟨a, ha, (norm a).symm.trans eq⟩
  · rintro ⟨h, mem, eq⟩
    exact ⟨_, List.mem_map.mpr ⟨h, mem, rfl⟩, (norm h).trans eq⟩

private theorem receive_own (w : World) (to : Id) (from_ : Option Id) (opened : List Nat)
    (raw : List Id) :
    w.canon to ∈ (receive w to from_ opened raw).ctx.grants ↔ represents w raw (w.canon to) := by
  have own (h : Id) : receiveAs w to h = w.canon to ↔ w.canon h = w.canon to := by
    by_cases eq : w.account h.account = w.account to.account
    · simp [receiveAs, eq]
    · have unequal : w.canon h ≠ w.canon to := fun same => eq (congrArg Id.account same)
      have raw_ne : h ≠ w.canon to := by
        rintro rfl
        exact eq (w.fixed _)
      simp [receiveAs, eq, unequal, raw_ne]
  simp [receive, represents, mem_sorted, own]

/-- Public signer marks and authenticated accounts are separate checks.
    Witness marks are the programs of authorized private witnesses. -/
structure Signers (w : World) where
  publicMarks : List Id
  signedAccounts : List Nat
  witnessMarks : List Id
  declaredPrivate : List Id
  publicOnly : ∀ g ∈ publicMarks, w.publicActor g = true
  privateOnly : ∀ g ∈ witnessMarks, w.account g.account = g.account ∧ w.privateAccount g.account = true ∧ w.privateBinding g.account = none
  verified : ∀ g ∈ declaredPrivate, w.canon g ∈ witnessMarks

inductive Entry (w : World) where
  | root (to : Id) (signers : Signers w)
  | fee (payer recipient amount : Nat)
  | asyncRoot (from_ to : Id)
  | claim (from_ to : Id)

def Entry.to {w : World} : Entry w → Id
  | .root to _ | .asyncRoot _ to | .claim _ to => to
  | .fee payer _ _ => nativeId payer

def Entry.sender {w : World} : Entry w → Option Id
  | .asyncRoot sender _ | .claim sender _ => some sender
  | _ => none

def Entry.raw (w : World) : Entry w → List Id
  | .root to e =>
    e.publicMarks.filter (fun h => decide (h.account ∈ e.signedAccounts)) ++
      if w.privateAccount (w.account to.account) then e.witnessMarks else e.declaredPrivate
  | .fee payer _ _ => [nativeId payer]
  | .asyncRoot .. | .claim .. => []

/-- Origins at an entry are stated in terms of the authenticated evidence. -/
def entryOrigin (w : World) (e : Entry w) (g : Id) : Prop :=
  match e with
  | .root to s =>
    (∃ h ∈ s.publicMarks, h.account ∈ s.signedAccounts ∧ w.canon h = g) ∨
      (represents w s.witnessMarks g ∧
        (w.privateAccount (w.account to.account) = true ∨ represents w s.declaredPrivate g))
  | .fee payer _ _ => w.canon (nativeId payer) = g
  | .asyncRoot .. | .claim .. => False

private def Entry.openingsRequired (w : World) (e : Entry w) : List Id :=
  match e with
  | .root _ s => e.raw w ++ s.declaredPrivate
  | _ => e.raw w

private theorem entry_iff (w : World) (e : Entry w) (g : Id) :
    represents w (e.raw w) g ↔ entryOrigin w e g := by
  cases e with
  | root to s =>
    have witness : represents w s.declaredPrivate g → represents w s.witnessMarks g := by
      rintro ⟨a, member, same⟩
      exact ⟨w.canon a, s.verified a member, (canon_twice w a).trans same⟩
    have marked : represents w (s.publicMarks.filter fun h => decide (h.account ∈ s.signedAccounts)) g ↔
        ∃ h ∈ s.publicMarks, h.account ∈ s.signedAccounts ∧ w.canon h = g := by
      simp [represents, and_assoc]
    rw [Entry.raw, represents_append, marked, entryOrigin]
    apply or_congr Iff.rfl
    cases w.privateAccount (w.account to.account) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_or]
      exact ⟨fun a => ⟨witness a, a⟩, And.right⟩
  | fee | asyncRoot | claim => simp [Entry.raw, entryOrigin, represents]

inductive Kind (w : World) where
  | sync (asked : List Id) (seeds : List Nat) (present : Presentation w)
  | promoted

structure Send (w : World) where
  from_ : Id
  to : Id
  kind : Kind w
  -- Verified registrations by surrounding work, in executor order.
  beforeSend : List Nat := []
  beforeDelivery : List Nat := []

private def atSend {w : World} (p : Position) (s : Send w) : Position :=
  {p with opened := s.beforeSend ++ p.opened}

def select (w : World) (p : Position) (ask : Id) : Option Id :=
  p.ctx.grants.find? fun h => decide (h = ask ∨
    (w.privateAccount (w.account p.reached.account) = true ∧
      known w p.opened ask.account = true ∧ w.canon h = w.canon ask))

theorem attachment_iff (w : World) (p : Position) (ask : Id) :
    (select w p ask).isSome = true ↔ ask ∈ p.ctx.grants ∨
      (w.privateAccount (w.account p.reached.account) = true ∧ known w p.opened ask.account = true ∧
        represents w p.ctx.grants (w.canon ask)) := by
  unfold select
  rw [List.find?_isSome]
  constructor
  · rintro ⟨h, mem, found⟩
    rcases decide_eq_true_eq.mp found with rfl | ⟨priv, opened, same⟩
    · exact .inl mem
    · exact .inr ⟨priv, opened, h, mem, same⟩
  · rintro (mem | ⟨priv, opened, h, mem, same⟩)
    · exact ⟨ask, mem, decide_eq_true_eq.mpr (.inl rfl)⟩
    · exact ⟨h, mem, decide_eq_true_eq.mpr (.inr ⟨priv, opened, same⟩)⟩

private theorem selected {w : World} {p : Position} {ask h : Id} (pick : select w p ask = some h) :
    h ∈ p.ctx.grants ∧ w.canon h = w.canon ask := by
  have ok := List.find?_some pick
  simp only [decide_eq_true_eq] at ok
  exact ⟨List.mem_of_find?_eq_some pick, ok.elim (congrArg w.canon) fun rest => rest.2.2⟩

private def wire (w : World) (s : Send w) (showAs : Presentation w) (g : Id) : Id :=
  if w.privateAccount (w.account s.from_.account) then
    if w.account g.account = w.account s.from_.account then ⟨s.from_.account, g.program⟩
    else if w.publicActor s.to && w.privateAccount g.account then
      ⟨showAs.address g, g.program⟩
    else g
  else g

private theorem wire_canon (w : World) (s : Send w) (showAs : Presentation w) (g : Id) :
    w.canon (wire w s showAs g) = w.canon g := by
  unfold wire
  split
  · split
    · rename_i eq
      simp [World.canon, eq]
    · split <;> simp [World.canon, showAs.opens]
  · rfl

private def sentGrants (w : World) (p : Position) (s : Send w) : List Id :=
  match s.kind with
  | .promoted => []
  | .sync asked _ showAs => (asked.filterMap (select w (atSend p s))).map (wire w s showAs)

private def seedMatch (w : World) (s : Send w) (seed : Nat) : Bool :=
  let account := w.account s.to.account
  if w.privateAccount account then w.privateBinding account == some (s.from_.program, seed)
  else w.publicPda s.from_.program seed == account

def matchedSeed (w : World) (s : Send w) : Option Nat :=
  match s.kind with
  | .promoted => none
  | .sync _ seeds _ => (sorted (· ≤ ·) seeds).find? (seedMatch w s)

/-- A direct seed origin names the resolved receiving actor, including its program. -/
def seedOrigin (w : World) (s : Send w) (g : Id) : Prop :=
  match s.kind with
  | .promoted => False
  | .sync _ seeds _ => w.canon s.to = g ∧ ∃ seed ∈ seeds, seedMatch w s seed = true ∧
      w.family s.from_.program seed = some (w.account s.to.account)

def attached (w : World) (s : Send w) (g : Id) : Prop :=
  match s.kind with
  | .promoted => False
  | .sync asks _ _ => represents w asks g

private def rawAfter (w : World) (p : Position) (s : Send w) : List Id :=
  let sent := sentGrants w p s
  if (matchedSeed w s).isSome then w.canon s.to :: sent else sent

private def openedAfter (w : World) (p : Position) (s : Send w) : List Nat :=
  s.beforeDelivery ++ s.from_.account :: (sentGrants w p s).map Id.account ++ (atSend p s).opened

def advance (w : World) (p : Position) (s : Send w) : Position :=
  receive w s.to (some s.from_) (openedAfter w p s) (rawAfter w p s)

-- A private synchronous reply reuses the address on which the caller was reached.
private def sourceOK (w : World) (p : Position) (s : Send w) : Prop :=
  w.canon s.from_ = w.canon p.reached ∧
  (if w.privateAccount (w.account p.reached.account) then
    match s.kind with
    | .promoted => True
    | .sync .. =>
      if p.ctx.sender = some s.to then s.from_ = p.reached
      else if known w (atSend p s).opened s.to.account && (w.account s.to.account == w.account p.reached.account)
        then s.from_ = w.canon p.reached else True
   else s.from_ = w.canon p.reached)

private def attachmentsOK (w : World) (p : Position) (s : Send w) : Bool :=
  match s.kind with
  | .promoted => true
  | .sync asks _ _ => asks.all fun a => (select w (atSend p s) a).isSome

private def familyOK (w : World) (s : Send w) : Bool :=
  (matchedSeed w s).all fun seed => w.family s.from_.program seed == some (w.account s.to.account)

structure ValidSend (w : World) (p : Position) (s : Send w) : Prop where
  source : sourceOK w p s
  destination : admittedName w (openedAfter w p s) s.to = true
  attachments : attachmentsOK w p s = true
  family : familyOK w s = true

private def feeContinuation (w : World) (e : Entry w) (past : List (Send w)) (s : Send w) : Prop :=
  match e with
  | .fee _ recipient _ => past = [] ∧ s.kind = .promoted ∧ s.to = nativeId recipient
  | _ => True

/-- An entry is already admitted. A private fee payer has a verified fee key.
    The initial registry contains the witnessed openings. History is newest first. -/
inductive Path (w : World) (feeKeys opened : List Nat) (e : Entry w) : List (Send w) → Position → Prop where
  | start (target : admittedName w opened e.to = true)
      (marks : ∀ h ∈ e.openingsRequired w, known w opened h.account = true)
      (fee : ∀ payer recipient amount, e = .fee payer recipient amount →
        w.account payer = payer ∧ w.privateAccount payer = true ∧ w.privateBinding payer = none ∧ payer ∈ feeKeys) :
      Path w feeKeys opened e [] (receive w e.to e.sender opened (e.raw w))
  | next {past p} (path : Path w feeKeys opened e past p) (s : Send w)
      (live : ValidSend w p s) (scope : feeContinuation w e past s) :
      Path w feeKeys opened e (s :: past) (advance w p s)

/-- A grant has an entry or seed origin with an uninterrupted suffix of explicit attachments. -/
def origin (w : World) (e : Entry w) (g : Id) : List (Send w) → Prop
  | [] => entryOrigin w e g
  | s :: past => seedOrigin w s g ∨ (attached w s g ∧ origin w e g past)


private theorem sent_iff {w : World} {p : Position} {s : Send w} (ok : ValidSend w p s) (g : Id) :
    represents w (sentGrants w p s) g ↔ attached w s g ∧ represents w p.ctx.grants g := by
  cases k : s.kind with
  | promoted => simp [sentGrants, attached, k, represents]
  | sync asks seeds showAs =>
    rw [attached, k]
    constructor
    · rintro ⟨h, mem, eq⟩
      simp only [sentGrants, k] at mem
      obtain ⟨held, chosen, rfl⟩ := List.mem_map.mp mem
      obtain ⟨ask, ha, pick⟩ := List.mem_filterMap.mp chosen
      obtain ⟨member, same⟩ := selected pick
      rw [wire_canon] at eq
      exact ⟨⟨ask, ha, same.symm.trans eq⟩, ⟨held, member, eq⟩⟩
    · rintro ⟨⟨ask, ha, eq⟩, _⟩
      have all : ∀ a ∈ asks, (select w (atSend p s) a).isSome = true := by
        simpa [attachmentsOK, k] using ok.attachments
      obtain ⟨held, pick⟩ := Option.isSome_iff_exists.mp (all ask ha)
      refine ⟨wire w s showAs held, ?_, (wire_canon ..).trans ((selected pick).2.trans eq)⟩
      simp only [sentGrants, k]
      exact List.mem_map.mpr ⟨held, List.mem_filterMap.mpr ⟨ask, ha, pick⟩, rfl⟩

private theorem seed_iff {w : World} {p : Position} {s : Send w} (ok : ValidSend w p s) (g : Id) :
    seedOrigin w s g ↔ (matchedSeed w s).isSome = true ∧ w.canon s.to = g := by
  cases k : s.kind with
  | promoted => simp [seedOrigin, matchedSeed, k]
  | sync asks seeds showAs =>
    rw [seedOrigin, k]
    constructor
    · rintro ⟨eq, seed, mem, validSeed, _⟩
      refine ⟨?_, eq⟩
      simp only [matchedSeed, k]
      exact List.find?_isSome.mpr ⟨seed, mem_sorted.mpr mem, validSeed⟩
    · rintro ⟨someSeed, eq⟩
      obtain ⟨seed, found⟩ := Option.isSome_iff_exists.mp someSeed
      have pick : (sorted (· ≤ ·) seeds).find? (seedMatch w s) = some seed := by
        simpa [matchedSeed, k] using found
      refine ⟨eq, seed, mem_sorted.mp (List.mem_of_find?_eq_some pick), List.find?_some pick, ?_⟩
      simpa [familyOK, found] using ok.family

/-- The issuer is the executing parent's program. The actual selected seed binds
    its family to the canonical account of the direct recipient. -/
theorem issuance_binding {w : World} {p : Position} {s : Send w} {g : Id}
    (ok : ValidSend w p s) (born : seedOrigin w s g) :
    s.from_.program = p.reached.program ∧ w.canon s.to = g ∧
      ∃ seed, matchedSeed w s = some seed ∧ w.family p.reached.program seed = some g.account := by
  obtain ⟨someSeed, rfl⟩ := (seed_iff ok g).mp born
  obtain ⟨seed, found⟩ := Option.isSome_iff_exists.mp someSeed
  have issuer := congrArg Id.program ok.source.1
  change s.from_.program = p.reached.program at issuer
  refine ⟨issuer, rfl, seed, found, ?_⟩
  simpa [familyOK, found, issuer, World.canon] using ok.family

private theorem raw_iff {w : World} {p : Position} {s : Send w} (ok : ValidSend w p s) (g : Id) :
    represents w (rawAfter w p s) g ↔ seedOrigin w s g ∨ (attached w s g ∧ represents w p.ctx.grants g) := by
  rw [seed_iff ok g, ← sent_iff ok g]
  cases fresh : (matchedSeed w s).isSome <;> simp [rawAfter, fresh]

/-- The witness for authority is reconstructed from entry evidence, seed checks,
    and the requested attachments along the history. -/
theorem grant_origin_iff {w : World} {keys opened : List Nat} {e : Entry w}
    {past : List (Send w)} {p : Position} (path : Path w keys opened e past p) (g : Id) :
    represents w p.ctx.grants g ↔ origin w e g past := by
  induction path with
  | start => exact (receive_represents ..).trans (entry_iff ..)
  | next prev s ok scope ih =>
    rw [advance, receive_represents, raw_iff ok, ih, origin]

theorem receiver_grant_iff {w : World} {keys opened : List Nat} {e : Entry w}
    {past : List (Send w)} {p : Position} (path : Path w keys opened e past p) :
    w.canon p.reached ∈ p.ctx.grants ↔ origin w e (w.canon p.reached) past := by
  rw [← grant_origin_iff path]
  cases path <;> exact (receive_own ..).trans (receive_represents ..).symm

/-- An explicit introduction point and the part of the path that retained its authority.
    The most recent delivery is first in each history. -/
theorem origin_iff_forwarded_from (w : World) (e : Entry w) (g : Id) (past : List (Send w)) :
    origin w e g past ↔ (entryOrigin w e g ∧ ∀ s ∈ past, attached w s g) ∨
      ∃ newer issuer older, past = newer ++ issuer :: older ∧ seedOrigin w issuer g ∧
        ∀ s ∈ newer, attached w s g := by
  induction past with
  | nil =>
    constructor
    · intro original; exact .inl ⟨original, by simp⟩
    · rintro (⟨original, _⟩ | ⟨newer, issuer, older, impossible, _⟩)
      · exact original
      · cases newer <;> cases impossible
  | cons s rest ih =>
    constructor
    · rintro (born | ⟨forward, before⟩)
      · exact .inr ⟨[], s, rest, rfl, born, by simp⟩
      · rcases ih.mp before with ⟨initial, carried⟩ | ⟨newer, issuer, older, eq, born, carried⟩
        · exact .inl ⟨initial, by simpa using And.intro forward carried⟩
        · exact .inr ⟨s :: newer, issuer, older, congrArg (s :: ·) eq, born,
            by simpa using And.intro forward carried⟩
    · rintro (⟨initial, carried⟩ | ⟨newer, issuer, older, eq, born, carried⟩)
      · exact .inr ⟨carried s (by simp), ih.mpr (.inl
          ⟨initial, fun a ha => carried a (List.mem_cons_of_mem _ ha)⟩)⟩
      · cases newer with
        | nil => cases eq; exact .inl born
        | cons head tail =>
          obtain ⟨rfl, restEq⟩ := List.cons.inj eq
          exact .inr ⟨carried _ (by simp), ih.mpr (.inr ⟨tail, issuer, older, restEq, born,
            fun a ha => carried a (List.mem_cons_of_mem _ ha)⟩)⟩

/-- On a path without an introduction of this grant, the earlier forwarding
    criterion follows for the canonical actor even if its presentation changes. -/
theorem unseeded_origin_iff (w : World) (e : Entry w) (g : Id) (past : List (Send w))
    (unseeded : ∀ s ∈ past, ¬ seedOrigin w s g) :
    origin w e g past ↔ entryOrigin w e g ∧ ∀ s ∈ past, attached w s g := by
  induction past with
  | nil => simp [origin]
  | cons s rest ih =>
    have no := unseeded s (by simp)
    rw [origin, ih (fun x hx => unseeded x (List.mem_cons_of_mem _ hx))]
    simp [no, and_left_comm, and_assoc]

theorem fee_origin_local {w : World} {keys opened : List Nat} {payer recipient amount : Nat}
    {past : List (Send w)} {p : Position} (path : Path w keys opened (.fee payer recipient amount) past p)
    {g : Id} (has : origin w (.fee payer recipient amount) g past) :
    past = [] ∧ w.canon (nativeId payer) = g := by
  cases path with
  | start => exact ⟨rfl, has⟩
  | next prev s ok scope =>
    obtain ⟨_, promoted, _⟩ := scope
    simp [origin, seedOrigin, attached, promoted] at has

/-- The fee entry is the prescribed transfer. Its promoted child receives a credit. -/
def feeDebit {w : World} (e : Entry w) (past : List (Send w)) (recipient amount : Nat) : Prop :=
  match e with
  | .fee _ to value => past = [] ∧ recipient = to ∧ amount = value
  | _ => True

theorem debit_iff_origin_and_funds {w : World} {keys opened : List Nat} {e : Entry w}
    {past : List (Send w)} {p : Position} (path : Path w keys opened e past p)
    (cap account : Nat) (view : Nat → Nat) (target : w.canon p.reached = nativeId account)
    (before recipient after : Nat) (amount : Fin (cap + 1)) :
    (feeDebit e past recipient amount.val ∧ native cap account view before (p.ctx, .transfer recipient amount)
      = .ok (.asyncCredit (nativeId recipient) amount.val, after)) ↔
    feeDebit e past recipient amount.val ∧ origin w e (nativeId account) past ∧
      amount.val ≤ before ∧ after = before - amount.val := by
  have own := receiver_grant_iff path
  rw [target] at own
  rw [← own]
  by_cases held : nativeId account ∈ p.ctx.grants <;> by_cases enough : amount.val ≤ before <;>
    simp [native, held, enough, eq_comm]

/-- A synchronous delivery at which the caller can choose the native request. -/
structure CallSite (w : World) where
  prior : List (Send w)
  caller : Id
  to : Id
  asks : List Id
  seeds : List Nat
  present : Presentation w
  beforeSend : List Nat := []
  beforeDelivery : List Nat := []

def CallSite.history {w : World} (c : CallSite w) : List (Send w) :=
  ⟨c.caller, c.to, .sync c.asks c.seeds c.present, c.beforeSend, c.beforeDelivery⟩ :: c.prior

theorem callable_balances_iff {P : Type} (one : P) (cap account : Nat) (view : Nat → Nat)
    {w : World} {keys opened : List Nat} {e : Entry w} (sites : P → CallSite w)
    (grants : P → List Id) (openedAt : P → List Nat)
    (paths : ∀ i, Path w keys opened e (sites i).history
      ⟨(sites i).to, ⟨some (sites i).caller, grants i⟩, openedAt i⟩)
    (target : ∀ i, w.canon (sites i).to = nativeId account)
    (foreign : ∀ i, (sites i).caller.program ≠ (nativeId account).program)
    {a b : Nat} (aFits : a ≤ cap) (bFits : b ≤ cap) :
    let c := viaRoutes cap account view (fun i => (sites i).caller) grants
    Bisimilar c c a b ↔ view a = view b ∧
      ((∃ i, origin w e (nativeId account) (sites i).history) → a = b) := by
  have access (i : P) : nativeId account ∈ grants i ↔ origin w e (nativeId account) (sites i).history := by
    simpa only [← target i] using receiver_grant_iff (paths i)
  simpa only [← access] using
    (viaRoutes_bisimilar_iff one cap account view (fun i => (sites i).caller) grants foreign aFits bFits)


section Examples
-- Symbolic identifiers. The three presentations 101..103 open to account 1.
private def address (a : Nat) := if a = 101 ∨ a = 102 ∨ a = 103 then 1 else
  if a = 202 then 2 else if a = 104 then 4 else a

private def publicActors : List Id := [⟨8, 7⟩, ⟨9, 7⟩, nativeId 20, nativeId 30, nativeId 31]

private def exampleWorld : World where
  account := address
  fixed := by intro a; unfold address; split <;> (repeat' split) <;> omega
  privateAccount := fun a => decide (a = 1 ∨ a = 2 ∨ a = 4)
  aliasPrivate := by
    intro a different
    unfold address at *
    split <;> (repeat' split) <;> simp_all
  publicActor := fun g => decide (g ∈ publicActors)
  publicPlacement := by
    intro g hg
    simp [publicActors] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rfl
  publicPda := fun program seed => 10 + program + seed
  privateBinding := fun a => if a = 4 then some (7, 4) else none
  family := fun program seed =>
    if program = 7 ∧ seed = 3 then some 20 else if program = 7 ∧ seed = 4 then some 4 else none

  prebound := by
    intro a issuer seed ok
    by_cases eq : a = 4
    · subst a
      have pair : (7, 4) = (issuer, seed) := Option.some.inj ok
      cases pair
      decide
    · simp [eq] at ok
  separate := by
    intro g a issuer seed ok pub
    simp [publicActors] at pub
    split at ok
    · cases ok
      rcases pub with rfl | rfl | rfl | rfl | rfl <;> decide
    · cases ok

private abbrev ew := exampleWorld
private def canonicalPresentation : Presentation ew := ⟨Id.account, fun _ => rfl⟩
private def evidence : Signers ew where
  publicMarks := [nativeId 30, nativeId 31]
  signedAccounts := [30]
  witnessMarks := [nativeId 1]
  declaredPrivate := [nativeId 101]
  publicOnly := by simp; decide
  privateOnly := by simp; decide
  verified := by simp; decide

private def exampleRoot : Entry ew := .root ⟨8, 7⟩ evidence
private def preopened := [101, 102, 104]
private def initial := receive ew exampleRoot.to exampleRoot.sender preopened (exampleRoot.raw ew)
private theorem initial_path : Path ew [2] preopened exampleRoot [] initial := by
  apply Path.start
  · rfl
  · intro h mem
    change h ∈ [nativeId 30, nativeId 101, nativeId 101] at mem
    simp at mem
    rcases mem with rfl | rfl <;> rfl
  · intro payer recipient amount eq
    cases eq

private def cut : Send ew := ⟨⟨8, 7⟩, ⟨9, 7⟩, .promoted, [], []⟩
private def afterCut := advance ew initial cut
private theorem cut_path : Path ew [2] preopened exampleRoot [cut] afterCut :=
  .next initial_path cut ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ trivial

private def issue (to : Id) (seed : Nat) : Send ew :=
  ⟨⟨9, 7⟩, to, .sync [] [seed] canonicalPresentation, [], []⟩

/-- After a real cut, the sender holds no grants. Public derivation and private
    witness binding can each grant the direct actor on a subsequent call. -/
theorem seed_after_promotion_example :
    let pub := issue (nativeId 20) 3
    let priv := issue (nativeId 104) 4
    let wrong := issue (nativeId 104) 3
    afterCut.ctx.grants = [] ∧
    Path ew [2] preopened exampleRoot [pub, cut] (advance ew afterCut pub) ∧
    (advance ew afterCut pub).ctx.grants = [nativeId 20] ∧
    Path ew [2] preopened exampleRoot [priv, cut] (advance ew afterCut priv) ∧
    (advance ew afterCut priv).ctx.grants = [nativeId 4] ∧
    Path ew [2] preopened exampleRoot [wrong, cut] (advance ew afterCut wrong) ∧
    (advance ew afterCut wrong).ctx.grants = [] ∧
    ¬ ValidSend ew afterCut ⟨⟨9, 7⟩, nativeId 20, .sync [nativeId 20] [3] canonicalPresentation, [], []⟩ := by
  exact ⟨rfl, .next cut_path _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ trivial, rfl,
    .next cut_path _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ trivial, rfl,
    .next cut_path _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ trivial, rfl, fun invalid => Bool.noConfusion invalid.attachments⟩

private def site (withSeed : Bool) : CallSite ew :=
  ⟨[cut], ⟨9, 7⟩, nativeId 20, [], [if withSeed then 3 else 4], canonicalPresentation, [], []⟩

private def atSite (withSeed : Bool) := advance ew afterCut (issue (nativeId 20) (if withSeed then 3 else 4))

private theorem site_path (b : Bool) : Path ew [2] preopened exampleRoot (site b).history
    ⟨(site b).to, ⟨some (site b).caller, (atSite b).ctx.grants⟩, (atSite b).opened⟩ := by
  cases b <;> exact .next cut_path _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ trivial

/-- Two reachable choices of the same foreign caller differ only in its offered seed.
    Both balances pass the threshold. Including the matching-seed route separates them. -/
theorem seed_changes_observations :
    let without := viaRoutes 10 20 (threshold 3) (fun _ : Unit => (site false).caller)
      (fun _ => (atSite false).ctx.grants)
    let both := viaRoutes 10 20 (threshold 3) (fun b : Bool => (site b).caller) (fun b => (atSite b).ctx.grants)
    Bisimilar without without 4 5 ∧ ¬ Bisimilar both both 4 5 := by
  constructor
  · apply (callable_balances_iff () 10 20 (threshold 3) (fun _ => site false)
      (fun _ => (atSite false).ctx.grants) (fun _ => (atSite false).opened)
      (fun _ => site_path false) (fun _ => rfl) (fun _ => (by decide : (7 : Nat) ≠ 0)) (by decide) (by decide)).mpr
    refine ⟨rfl, ?_⟩
    rintro ⟨_, has⟩
    have impossible := (receiver_grant_iff (site_path false)).mpr has
    exact False.elim (List.not_mem_nil impossible)
  · intro same
    have auth := (callable_balances_iff true 10 20 (threshold 3) site
      (fun b => (atSite b).ctx.grants) (fun b => (atSite b).opened)
      site_path (fun _ => rfl) (fun _ => (by decide : (7 : Nat) ≠ 0)) (by decide) (by decide)).mp same
    have granted := (receiver_grant_iff (site_path true)).mp (by decide)
    have impossible : 4 = 5 := auth.2 ⟨true, granted⟩
    cases impossible

private def relay : Send ew := ⟨⟨8, 7⟩, ⟨2, 9⟩, .sync [nativeId 101] [] canonicalPresentation, [], []⟩
private def router := advance ew initial relay
private def onward : Send ew :=
  ⟨⟨202, 9⟩, nativeId 102, .sync [nativeId 102] [] canonicalPresentation, [], []⟩

/-- The public and private routers actually hold the same spelling of the grant.
    The private router can name its other registered alias. The native receiver
    obtains the exact grant under its canonical ID. -/
theorem alias_forwarding_example :
    nativeId 101 ∈ initial.ctx.grants ∧ select ew initial (nativeId 102) = none ∧
    router.ctx.grants = [nativeId 101] ∧ select ew router (nativeId 102) = some (nativeId 101) ∧
    select ew router (nativeId 103) = none ∧ select ew router ⟨102, 5⟩ = none ∧
    Path ew [2] preopened exampleRoot [onward, relay] (advance ew router onward) ∧
    known ew preopened 202 = false ∧ known ew (advance ew router onward).opened 202 = true ∧
    native 10 1 (threshold 3) 5 ((advance ew router onward).ctx, .transfer 8 ⟨5, by decide⟩) =
      .ok (.asyncCredit (nativeId 8) 5, 0) := by
  have first : Path ew [2] preopened exampleRoot [relay] router :=
    .next initial_path relay ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ trivial
  exact ⟨by decide, rfl, rfl, rfl, rfl, rfl,
    .next first onward ⟨⟨rfl, trivial⟩, rfl, rfl, rfl⟩ trivial, rfl, rfl, rfl⟩

/-- Another registered opening can be used on the send after it becomes available. -/
theorem opening_order_example :
    let later := {onward with kind := .sync [nativeId 103] [] canonicalPresentation, beforeDelivery := [103]}
    let earlier := {later with beforeSend := [103], beforeDelivery := []}
    ¬ ValidSend ew router later ∧
      Path ew [2] preopened exampleRoot [earlier, relay] (advance ew router earlier) := by
  have first : Path ew [2] preopened exampleRoot [relay] router :=
    .next initial_path relay ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ trivial
  exact ⟨fun invalid => Bool.noConfusion invalid.attachments,
    .next first _ ⟨⟨rfl, trivial⟩, rfl, rfl, rfl⟩ trivial⟩

theorem fee_entry_example :
    let fee : Entry ew := .fee 2 20 3
    let start := receive ew fee.to fee.sender preopened (fee.raw ew)
    let credit : Send ew := ⟨nativeId 202, nativeId 20, .promoted, [], []⟩
    let child := advance ew start credit
    Path ew [2] preopened fee [credit] child ∧ start.ctx.grants = [nativeId 2] ∧ child.ctx.grants = [] ∧
    native 10 2 id 5 (start.ctx, .transfer 20 ⟨3, by decide⟩) = .ok (.asyncCredit (nativeId 20) 3, 2) ∧
    native 10 20 id 2 (child.ctx, .credit ⟨3, by decide⟩) = .ok (.quiet, 5) ∧
    nativeId 2 ∉ initial.ctx.grants ∧ nativeId 30 ∈ initial.ctx.grants ∧ nativeId 31 ∉ initial.ctx.grants ∧
    feeDebit fee [] 20 3 ∧ ¬feeDebit fee [] 20 4 ∧ ¬feeDebit fee [] 30 3 := by
  refine ⟨.next (.start rfl ?_ ?_) _ ⟨⟨rfl, trivial⟩, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl, by decide, by decide, by decide, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro h mem
    rcases List.mem_singleton.mp mem with rfl
    rfl
  · rintro payer recipient amount eq
    cases eq
    exact ⟨rfl, rfl, rfl, by decide⟩
  · rintro ⟨_, _, impossible⟩
    cases impossible
  · rintro ⟨_, impossible, _⟩
    cases impossible
end Examples

end Authority

/-! ## Computing observable distinctions

Compare states by refining the observations allowed at each finite depth.
Individual properties can then be read off the resulting partitions.
-/
namespace Observation

/-- Agreement on every input word of length at most the given horizon. -/
def Through {I O E S T : Type} (c : Coalgebra I O E S) (d : Coalgebra I O E T)
    (horizon : Nat) (s : S) (t : T) : Prop :=
  ∀ inputs : List I, inputs.length ≤ horizon → observe c s inputs = observe d t inputs

@[simp] private theorem through_zero {I O E S T : Type} (c : Coalgebra I O E S)
    (d : Coalgebra I O E T) (s : S) (t : T) : Through c d 0 s t := by
  intro inputs short
  cases inputs <;> simp_all [observe]

/-- One refinement compares each immediate outcome and the preceding-depth
    classes of the two successors. A rejection terminates the experiment. -/
theorem through_succ {I O E S T : Type} (c : Coalgebra I O E S) (d : Coalgebra I O E T)
    (n : Nat) (s : S) (t : T) :
    Through c d (n + 1) s t ↔ ∀ i, Match (Through c d n) (c s i) (d t i) := by
  constructor
  · intro same i
    have first := same [i] (by simp)
    cases hc : c s i with
    | error e => cases hd : d t i <;> simp_all [Match, observe]
    | ok a =>
      obtain ⟨o, s'⟩ := a
      cases hd : d t i with
      | error e => simp [observe, hc, hd] at first
      | ok b =>
        obtain ⟨_, t'⟩ := b
        refine ⟨by simpa [observe, hc, hd] using first, ?_⟩
        intro rest bound
        have seq := same (i :: rest) (by simpa using bound)
        exact (List.cons.inj (by simpa only [observe, hc, hd] using seq)).2
  · intro step inputs bound
    cases inputs with
    | nil => rfl
    | cons i rest =>
      have matched := step i
      cases hc : c s i with
      | error e => cases hd : d t i <;> simp_all [Match, observe]
      | ok a =>
        obtain ⟨o, s'⟩ := a
        cases hd : d t i with
        | error e => simp [hc, hd, Match] at matched
        | ok b =>
          obtain ⟨o', t'⟩ := b
          obtain ⟨eq, again⟩ : o = o' ∧ Through c d n s' t' := by
            simpa [hc, hd, Match] using matched
          simp [observe, hc, hd, eq, again rest (by simpa using bound)]

theorem bisimilar_iff_all_depths {I O E S T : Type} {c : Coalgebra I O E S} {d : Coalgebra I O E T}
    {s : S} {t : T} : Bisimilar c d s t ↔ ∀ n, Through c d n s t := by
  rw [bisimilar_iff_observations]
  exact ⟨fun same _ inputs _ => same inputs, fun all inputs => all inputs.length inputs (by omega)⟩

private def forwardRequest {I O : Type} : Unit → I → Calls I O (O × Unit) :=
  fun _ i => .ask i fun o => .done (o, ())

private theorem observe_forwardRequest {I O E S : Type} (c : Coalgebra I O E S) (s : S) (inputs : List I) :
    observe (wrap forwardRequest c) ((), s) inputs = observe c s inputs := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    cases result : c s i with
    | error e => simp [observe, wrap, forwardRequest, Calls.run, result]
    | ok pair =>
      obtain ⟨o, next⟩ := pair
      simp only [observe, wrap, forwardRequest, Calls.run, result, List.cons.injEq, true_and]
      exact ih next

/-- Fixed traces are complete tests for substitution into every stateful,
    adaptive wrapper in this deterministic fragment. -/
theorem fixed_traces_iff_all_wrappers {I O E S T : Type} {c : Coalgebra I O E S}
    {d : Coalgebra I O E T} {s : S} {t : T} :
    (∀ inputs, observe c s inputs = observe d t inputs) ↔
      ∀ (J V W : Type) (plan : W → J → Calls I O (V × W)) (w : W) (inputs : List J),
        observe (wrap plan c) (w, s) inputs = observe (wrap plan d) (w, t) inputs := by
  constructor
  · intro words J V W plan w
    exact bisimilar_iff_observations.mp (wrapper_congruence plan w (bisimilar_iff_observations.mpr words))
  · intro all inputs
    simpa only [observe_forwardRequest] using all I O Unit forwardRequest () inputs

/-- Only unit credits delivered by a native-program peer. A successful response
    is quiet and the only possible rejection on a valid balance is overflow. -/
def unitCredits (cap : Nat) (positive : 0 < cap) : Coalgebra Unit Response Rejection Nat :=
  fun b _ => native cap 0 (fun _ => 0) b (⟨some (nativeId 1), []⟩, .credit ⟨1, by omega⟩)

private theorem unit_step (cap : Nat) (positive : 0 < cap) (b : Nat) (i : Unit) :
    unitCredits cap positive b i = (if b < cap then .ok (.quiet, b + 1) else .error .overflow) := by
  by_cases room : b < cap
  · simp [unitCredits, native, nativeId, room, show b + 1 ≤ cap by omega]
  · simp [unitCredits, native, nativeId, room, show ¬ b + 1 ≤ cap by omega]

private theorem unit_forall {p : Unit → Prop} : (∀ i, p i) ↔ p () :=
  ⟨fun all => all (), fun only i => by cases i; exact only⟩

/-- At horizon n, the observable summary is remaining capacity truncated at n. -/
theorem unit_credit_depth_iff (cap : Nat) (positive : 0 < cap) (n : Nat) {a b : Nat}
    (aFits : a ≤ cap) (bFits : b ≤ cap) :
    Through (unitCredits cap positive) (unitCredits cap positive) n a b ↔
      min n (cap - a) = min n (cap - b) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    rw [through_succ, unit_forall]
    by_cases left : a < cap <;> by_cases right : b < cap
    · have next := ih (a := a + 1) (b := b + 1) (by omega) (by omega)
      simp [unit_step, left, right, Match, next] <;> omega
    all_goals simp [unit_step, left, right, Match] <;> omega

/-- Every integer from zero through min(n, cap) is a realized depth-n class. -/
theorem unit_depth_summary_range (cap n r : Nat) :
    (∃ b : Fin (cap + 1), min n (cap - b.val) = r) ↔ r ≤ min n cap := by
  constructor
  · rintro ⟨b, eq⟩
    omega
  · intro bound
    refine ⟨⟨cap - r, by omega⟩, ?_⟩
    change min n (cap - (cap - r)) = r
    omega

theorem first_unit_credit_distinction (cap : Nat) (positive : 0 < cap) {a b : Nat}
    (lt : a < b) (fits : b ≤ cap) :
    let c := unitCredits cap positive
    Through c c (cap - b) a b ∧ ¬ Through c c (cap - b + 1) a b := by
  dsimp only
  rw [unit_credit_depth_iff cap positive _ (by omega) fits, unit_credit_depth_iff cap positive _ (by omega) fits]
  omega

theorem unit_credit_bisimilar_iff (cap : Nat) (positive : 0 < cap) {a b : Nat}
    (aFits : a ≤ cap) (bFits : b ≤ cap) :
    Bisimilar (unitCredits cap positive) (unitCredits cap positive) a b ↔ a = b := by
  constructor
  · intro same
    have enough := (unit_credit_depth_iff cap positive cap aFits bFits).mp ((bisimilar_iff_all_depths.mp same) cap)
    omega
  · rintro rfl
    exact bisimilar_iff_observations.mpr fun _ => rfl

/-- A deterministic implementation preserving the credit decisions from every
    valid starting balance must encode those balances distinctly. -/
theorem exact_credit_encoding_injective {S : Type} (cap : Nat) (positive : 0 < cap)
    (machine : Coalgebra Unit Response Rejection S) (encode : Fin (cap + 1) → S)
    (faithful : ∀ b : Fin (cap + 1), Bisimilar (unitCredits cap positive) machine b.val (encode b)) :
    ∀ a b, encode a = encode b → a = b := by
  intro a b same
  apply Fin.ext
  apply (unit_credit_bisimilar_iff cap positive (by omega) (by omega)).mp
  apply bisimilar_iff_observations.mpr
  intro inputs
  calc
    _ = observe machine (encode a) inputs := bisimilar_iff_observations.mp (faithful a) inputs
    _ = observe machine (encode b) inputs := by rw [same]
    _ = _ := (bisimilar_iff_observations.mp (faithful b) inputs).symm

/-- When the sending and receiving holdings already fit under one cap, a funded
    transfer delivers a fitting credit and preserves their combined balance. -/
theorem funded_credit_under_supply (cap sender recipient funds balance after : Nat)
    (ctx : Context) (amount : Fin (cap + 1)) (combined : funds + balance ≤ cap)
    (sent : native cap sender id funds (ctx, .transfer recipient amount) =
      .ok (.asyncCredit (nativeId recipient) amount.val, after)) :
    native cap recipient id balance (⟨some (nativeId sender), []⟩, .credit amount) =
      .ok (.quiet, balance + amount.val) ∧ after + (balance + amount.val) = funds + balance := by
  by_cases held : nativeId sender ∈ ctx.grants
  · by_cases enough : amount.val ≤ funds
    · have debit : funds - amount.val = after := by simpa [native, held, enough] using sent
      have fits : balance + amount.val ≤ cap := by omega
      exact ⟨by simp [native, nativeId, fits], by omega⟩
    · simp [native, held, enough] at sent
  · simp [native, held] at sent

/-- A native peer supplies the credit; a reader from another program sees the
    resulting view. The accounts, amounts, and lack of grants are common inputs. -/
private def creditAndRead {cap : Nat} (account : Nat) (amount : Fin (cap + 1)) : List (Input cap) :=
  [(⟨some (nativeId (account + 1)), []⟩, .credit amount), (⟨some ⟨account + 2, 1⟩, []⟩, .readBalance)]

def CommonCreditReads (cap account : Nat) (view : Nat → Nat) (a b : Nat) : Prop :=
  ∀ amount : Fin (cap + 1), a + amount.val ≤ cap → b + amount.val ≤ cap →
    observe (native cap account view) a (creditAndRead account amount) =
    observe (native cap account view) b (creditAndRead account amount)

/-- For two successful credits of the same amount, all observed differences
    come from the view of the two updated balances. Zero credit includes today's read. -/
theorem common_credit_reads_iff (cap account : Nat) (view : Nat → Nat) (a b : Nat) :
    CommonCreditReads cap account view a b ↔
      ∀ n, a + n ≤ cap → b + n ≤ cap → view (a + n) = view (b + n) := by
  have atAmount (amount : Fin (cap + 1)) (fa : a + amount.val ≤ cap) (fb : b + amount.val ≤ cap) :
      observe (native cap account view) a (creditAndRead account amount) =
      observe (native cap account view) b (creditAndRead account amount) ↔
      view (a + amount.val) = view (b + amount.val) := by
    simp [creditAndRead, observe, native, nativeId, fa, fb]
  constructor
  · intro same n fa fb
    let amount : Fin (cap + 1) := ⟨n, by omega⟩
    exact (atAmount amount fa fb).mp (same amount fa fb)
  · intro same amount fa fb
    exact (atAmount amount fa fb).mpr (same amount.val fa fb)

theorem threshold_common_credit_reads_iff (cap account k : Nat) {a b : Nat}
    (aFits : a ≤ cap) (bFits : b ≤ cap) :
    CommonCreditReads cap account (threshold k) a b ↔ (cap < k ∨ min a k = min b k) := by
  rw [common_credit_reads_iff]
  by_cases reachable : k ≤ cap
  · rw [or_iff_right (by omega : ¬ cap < k)]
    constructor
    · intro same
      have probe := same (k - max a b) (by omega) (by omega)
      by_cases ha : k ≤ a + (k - max a b) <;> by_cases hb : k ≤ b + (k - max a b) <;>
        simp [threshold, ha, hb] at probe <;> omega
    · intro eq n _ _
      by_cases ha : k ≤ a + n <;> by_cases hb : k ≤ b + n <;>
        simp [threshold, ha, hb] <;> omega
  · constructor
    · intro _; exact .inl (by omega)
    · intro _ n fa fb
      simp [threshold, show ¬ k ≤ a + n by omega, show ¬ k ≤ b + n by omega]

/-- Both alternatives have a real funded sender for the same unit credit.
    The grant belongs to that sender. The reader holds no grants. -/
theorem funded_credit_separates_equal_reads :
    let view := threshold 3
    let c := native 6 0 view
    let experiment := creditAndRead (cap := 6) 0 ⟨1, by decide⟩
    Bisimilar (reads 6 0 view) (reads 6 0 view) 1 2 ∧
    native 6 1 id 1 (authorizedTransfer 1 0 ⟨1, by decide⟩) =
      .ok (.asyncCredit (nativeId 0) 1, 0) ∧
    observe c 1 experiment = [.ok .quiet, .ok (.syncReply ⟨2, 1⟩ 0 false)] ∧
    observe c 2 experiment = [.ok .quiet, .ok (.syncReply ⟨2, 1⟩ 1 false)] := by
  exact ⟨(read_bisimilar_iff ..).mpr rfl, rfl, rfl, rfl⟩

/-- Each comparison through balance 4 admits a positive credit. The two other
    balances share an additional successful test that distinguishes them. -/
theorem common_success_can_fail_transitivity :
    let view := fun b : Nat => if b = 3 then 1 else 0
    CommonCreditReads 5 0 view 0 4 ∧ CommonCreditReads 5 0 view 4 1 ∧ ¬ CommonCreditReads 5 0 view 0 1 := by
  dsimp only
  simp only [common_credit_reads_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro n _ bound
    simp [show 0 + n ≠ 3 by omega, show n ≠ 3 by omega, show 4 + n ≠ 3 by omega]
  · intro n bound _
    simp [show 4 + n ≠ 3 by omega, show 1 + n ≠ 3 by omega]
  · intro same
    have impossible : (0 : Nat) = 1 := same 2 (by decide) (by decide)
    cases impossible
end Observation

/-! ## The behavioral quotient of grant histories

A command fixes a send, including any certified registrations supplied by its
environment. The observation is acceptance or rejection. Success follows the
delivery to the next actor. These are continuations of ordinary entries.
-/
namespace Authority

private instance (w : World) (p : Position) (s : Send w) : Decidable (sourceOK w p s) := by
  unfold sourceOK
  cases s.kind <;> dsimp <;> split <;> infer_instance

private instance (w : World) (p : Position) (s : Send w) : Decidable (ValidSend w p s) :=
  decidable_of_iff (sourceOK w p s ∧ admittedName w (openedAfter w p s) s.to = true ∧
    attachmentsOK w p s = true ∧ familyOK w s = true) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.source, h.destination, h.attachments, h.family⟩⟩

def sends (w : World) : Coalgebra (Send w) Unit Unit Position := fun p s =>
  if ValidSend w p s then .ok ((), advance w p s) else .error ()

def SameOpenings (w : World) (xs ys : List Nat) : Prop :=
  ∀ a, known w xs a = known w ys a

private theorem known_append (w : World) (xs ys : List Nat) (a : Nat) :
    known w (xs ++ ys) a = (decide (a ∈ xs) || known w ys a) := by
  simp [known, or_left_comm, or_assoc]

private theorem openings_prefix {w : World} {xs ys : List Nat} (same : SameOpenings w xs ys)
    (prefix_ : List Nat) : SameOpenings w (prefix_ ++ xs) (prefix_ ++ ys) := by
  intro a
  simp only [known_append, same a]

private theorem known_canon (w : World) (xs : List Nat) (a : Nat) :
    known w xs (w.account a) = true := by simp [known, w.fixed]

/-- At a private sender, the ordered search picks one held presentation for
    each canonical actor. At a public sender it looks up the literal request. -/
def representative (w : World) (p : Position) (g : Id) : Option Id :=
  if w.privateAccount (w.account p.reached.account) then
    p.ctx.grants.find? fun h => decide (w.canon h = w.canon g)
  else p.ctx.grants.find? fun h => decide (h = g)

private def HeldKnown (w : World) (p : Position) : Prop :=
  ∀ g ∈ p.ctx.grants, known w p.opened g.account = true

private theorem receive_known (w : World) (to : Id) (from_ : Option Id) (xs : List Nat)
    (raw : List Id) (reg : ∀ g ∈ raw, known w xs g.account = true) :
    HeldKnown w (receive w to from_ xs raw) := by
  intro g mem
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (mem_sorted.mp mem)
  unfold receiveAs
  split
  · exact known_canon w xs h.account
  · exact reg h hh

private theorem advance_known (w : World) (p : Position) (s : Send w) :
    HeldKnown w (advance w p s) := by
  apply receive_known
  have reg (g) (h : g ∈ sentGrants w p s) : known w (openedAfter w p s) g.account = true := by
    simp [known, openedAfter, List.mem_map.mpr ⟨g, h, rfl⟩]
  intro g mem
  unfold rawAfter at mem
  split at mem
  · rcases List.mem_cons.mp mem with rfl | hg
    · exact known_canon ..
    · exact reg g hg
  · exact reg g mem

private theorem path_known {w : World} {keys xs : List Nat} {e : Entry w}
    {past : List (Send w)} {p : Position} (path : Path w keys xs e past p) : HeldKnown w p := by
  cases path with
  | start target marks fee =>
    apply receive_known
    intro g hg
    apply marks
    cases e <;> simp_all [Entry.openingsRequired]
  | next => exact advance_known w _ _

private theorem heldKnown_atSend {w : World} {p : Position} (reg : HeldKnown w p) (s : Send w) :
    HeldKnown w (atSend p s) := by
  intro g hg
  simp [atSend, known_append, reg g hg]

private theorem select_eq (w : World) (p : Position) (reg : HeldKnown w p) (g : Id) :
    select w p g = (if w.privateAccount (w.account p.reached.account) &&
      !known w p.opened g.account then none else representative w p g) := by
  cases priv : w.privateAccount (w.account p.reached.account) with
  | false => simp [select, representative, priv]
  | true =>
    cases seen : known w p.opened g.account with
    | false =>
      have absent : g ∉ p.ctx.grants := fun mem => by simpa [seen] using reg g mem
      simpa [select, priv, seen] using (fun h (hh : h ∈ p.ctx.grants) (eq : h = g) => absent (eq ▸ hh))
    | true =>
      have same (h : Id) : (h = g ∨ w.canon h = w.canon g) ↔ w.canon h = w.canon g :=
        ⟨fun alt => alt.elim (congrArg w.canon) id, Or.inr⟩
      simp [select, representative, priv, seen, same]

private def SameControl (p q : Position) : Prop :=
  p.reached = q.reached ∧ p.ctx.sender = q.ctx.sender

private def SameFuture (w : World) (p q : Position) : Prop :=
  SameControl p q ∧ SameOpenings w p.opened q.opened ∧
  (∀ g, representative w p g = representative w q g) ∧ HeldKnown w p ∧ HeldKnown w q

private theorem valid_congr {w : World} {p q : Position} {s : Send w} (control : SameControl p q)
    (before : SameOpenings w (atSend p s).opened (atSend q s).opened)
    (after : SameOpenings w (openedAfter w p s) (openedAfter w q s))
    (att : attachmentsOK w p s = attachmentsOK w q s) : ValidSend w p s ↔ ValidSend w q s := by
  have src : sourceOK w p s ↔ sourceOK w q s := by
    simp only [sourceOK, control.1, control.2, before s.to.account]
  have dest : admittedName w (openedAfter w p s) s.to = admittedName w (openedAfter w q s) s.to := by
    simp only [admittedName, after s.to.account]
  exact ⟨fun ok => ⟨src.mp ok.source, dest ▸ ok.destination, att ▸ ok.attachments, ok.family⟩,
    fun ok => ⟨src.mpr ok.source, dest ▸ ok.destination, att ▸ ok.attachments, ok.family⟩⟩

private theorem advance_same {w : World} {p q : Position} (same : SameFuture w p q) (s : Send w) :
    (ValidSend w p s ↔ ValidSend w q s) ∧ (advance w p s).ctx.grants = (advance w q s).ctx.grants ∧
      SameFuture w (advance w p s) (advance w q s) := by
  obtain ⟨⟨reached, sender⟩, opened, reps, hp, hq⟩ := same
  have before := openings_prefix opened s.beforeSend
  unfold SameOpenings at before
  have picks (g : Id) : select w (atSend p s) g = select w (atSend q s) g := by
    simp only [select_eq w _ (heldKnown_atSend hp s), select_eq w _ (heldKnown_atSend hq s)]
    change (if w.privateAccount (w.account p.reached.account) &&
      !known w (s.beforeSend ++ p.opened) g.account then none else representative w p g) = _
    rw [reached, before, reps]
    rfl
  have sent : sentGrants w p s = sentGrants w q s := by
    cases kind : s.kind <;> simp [sentGrants, kind, funext picks]
  have after : SameOpenings w (openedAfter w p s) (openedAfter w q s) := by
    intro a
    have withFrom (xs : List Nat) : known w (s.from_.account :: xs) a =
        (decide (a = s.from_.account) || known w xs a) := by simp [known, or_left_comm, or_assoc]
    simp only [openedAfter, sent, atSend, known_append, withFrom, before]
  have att : attachmentsOK w p s = attachmentsOK w q s := by
    cases kind : s.kind <;> simp [attachmentsOK, kind, picks]
  have raw : rawAfter w p s = rawAfter w q s := by simp only [rawAfter, sent]
  refine ⟨valid_congr ⟨reached, sender⟩ before after att, by simp only [advance, receive, raw],
    ⟨rfl, rfl⟩, after, ?_, advance_known w p s, advance_known w q s⟩
  intro g
  simp only [advance, receive, representative, raw]

private theorem future_bisimulation (w : World) : Bisimulation (sends w) (sends w) (SameFuture w) := by
  intro p q same s
  obtain ⟨accepts, _, next⟩ := advance_same same s
  by_cases ok : ValidSend w q s <;> simp [sends, accepts, ok, Match, next]

private theorem observes_one (w : World) (p : Position) (s : Send w) :
    observe (sends w) p [s] = [.ok ()] ↔ ValidSend w p s := by
  by_cases ok : ValidSend w p s <;> simp [observe, sends, ok]

private theorem observes_two (w : World) (p : Position) (s t : Send w) :
    observe (sends w) p [s, t] = [.ok (), .ok ()] ↔
      ValidSend w p s ∧ ValidSend w (advance w p s) t := by
  by_cases ok : ValidSend w p s <;> by_cases next : ValidSend w (advance w p s) t <;>
    simp [observe, sends, ok, next]

private theorem public_canon (w : World) (g : Id)
    (pub : w.privateAccount (w.account g.account) = false) : w.canon g = g := by
  have fixed : w.account g.account = g.account := Decidable.byContradiction fun h => by
    simpa [pub] using w.aliasPrivate g.account h
  cases g
  simp_all [World.canon]

private theorem admitted_public (w : World) (xs : List Nat) (g : Id) (pub : w.publicActor g = true) :
    admittedName w xs g = true := by
  have fixed := congrArg Id.account (public_canon w g (w.publicPlacement g pub))
  simp [admittedName, known, show w.account g.account = g.account from fixed, pub]

private def openingTest (w : World) (from_ : Id) (a : Nat) : Send w :=
  ⟨w.canon from_, nativeId a, .promoted, [], []⟩

private theorem opening_test (w : World) (p : Position) (a : Nat) (alias_ : w.account a ≠ a) :
    ValidSend w p (openingTest w p.reached a) ↔ known w p.opened a = true := by
  have diff : a ≠ w.account p.reached.account := by
    rintro rfl
    exact alias_ (w.fixed _)
  have dest : admittedName w (openedAfter w p (openingTest w p.reached a)) (nativeId a) =
      known w p.opened a := by
    simp [openingTest, admittedName, openedAfter, sentGrants, atSend, nativeId, World.canon, known,
      w.aliasPrivate a alias_, alias_, diff]
  refine ⟨fun ok => dest ▸ ok.destination, fun reg => ⟨?_, dest.trans reg, rfl, rfl⟩⟩
  simp [sourceOK, openingTest, canon_twice]

private def identityPresentation (w : World) : Presentation w := ⟨Id.account, fun _ => rfl⟩

private def handoff (w : World) (source relay ask : Id) : Send w :=
  ⟨source, relay, .sync [ask] [] (identityPresentation w), [], []⟩

private def probeName (w : World) (source g : Id) : Id :=
  if w.privateAccount (w.account source.account) then w.canon g else g

private theorem probe_select (w : World) (p : Position) (g : Id) :
    select w p (probeName w p.reached g) = representative w p g := by
  cases priv : w.privateAccount (w.account p.reached.account) with
  | false => simp [select, probeName, representative, priv]
  | true =>
    have same (h : Id) : (h = w.canon g ∨ w.canon h = w.canon g) ↔ w.canon h = w.canon g := by
      exact ⟨fun alt => alt.elim (fun eq => by simp [eq]) id, Or.inr⟩
    have registered : known w p.opened (w.canon g).account = true := known_canon ..
    simp only [probeName, representative, select, priv, if_true, registered, canon_twice, true_and, same]

private theorem handoff_valid (w : World) (p : Position) (relay ask : Id)
    (pub : w.publicActor relay = true) :
    ValidSend w p (handoff w p.reached relay ask) ↔ (select w p ask).isSome = true := by
  have att : attachmentsOK w p (handoff w p.reached relay ask) = (select w p ask).isSome := by
    simp [handoff, attachmentsOK, atSend]
  refine ⟨fun ok => att ▸ ok.attachments, fun pick =>
    ⟨?_, admitted_public w _ relay pub, att.trans pick, rfl⟩⟩
  cases priv : w.privateAccount (w.account p.reached.account) with
  | false => simp [sourceOK, handoff, priv, public_canon w p.reached priv]
  | true =>
    have diff : w.account relay.account ≠ w.account p.reached.account := by
      intro same
      have other := w.publicPlacement relay pub
      simp_all
    simp [sourceOK, handoff, priv, diff]

private def published (w : World) (source g : Id) : Id :=
  if w.privateAccount (w.account source.account) ∧ w.account g.account = w.account source.account
  then ⟨source.account, g.program⟩ else g

private theorem delivered_handoff (w : World) (p : Position) (relay ask h : Id)
    (pub : w.publicActor relay = true) (found : select w p ask = some h) :
    (advance w p (handoff w p.reached relay ask)).ctx.grants = [published w p.reached h] := by
  have emitted : wire w (handoff w p.reached relay ask) (identityPresentation w) h = published w p.reached h := by
    cases priv : w.privateAccount (w.account p.reached.account) <;>
      by_cases own : w.account h.account = w.account p.reached.account <;>
      simp [wire, published, handoff, identityPresentation, priv, own]
  simp [advance, receive, rawAfter, matchedSeed, sentGrants, handoff, atSend, sorted, insertSorted,
    found, public_receiveAs w relay _ pub]
  exact emitted

private theorem relay_test (w : World) (p : Position) (relay g name : Id) (pub : w.publicActor relay = true) :
    observe (sends w) p [handoff w p.reached relay (probeName w p.reached g), handoff w relay relay name] =
      [.ok (), .ok ()] ↔ (representative w p g).map (published w p.reached) = some name := by
  let first := handoff w p.reached relay (probeName w p.reached g)
  change observe (sends w) p [first, _] = _ ↔ _
  rw [observes_two, handoff_valid w p _ _ pub, probe_select]
  cases pick : representative w p g with
  | none => simp
  | some h =>
    have sent := delivered_handoff w p relay _ h pub ((probe_select w p g).trans pick)
    have second := handoff_valid w (advance w p first) relay name pub
    change (ValidSend w (advance w p first) (handoff w relay relay name) ↔ _) at second
    rw [second]
    change (advance w p first).ctx.grants = _ at sent
    simp only [select, sent, show (advance w p first).reached = relay from rfl, w.publicPlacement relay pub]
    simp

private theorem receiveAs_idem (w : World) (to g : Id) :
    receiveAs w to (receiveAs w to g) = receiveAs w to g := by
  by_cases own : w.account g.account = w.account to.account <;>
    simp [receiveAs, own, World.canon, w.fixed]

private theorem path_normal {w : World} {keys xs : List Nat} {e : Entry w}
    {past : List (Send w)} {p : Position} (path : Path w keys xs e past p) {g : Id}
    (member : g ∈ p.ctx.grants) : receiveAs w p.reached g = g := by
  have received (to : Id) (from_ : Option Id) (opened : List Nat) (raw : List Id)
      (hg : g ∈ (receive w to from_ opened raw).ctx.grants) : receiveAs w to g = g := by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (mem_sorted.mp hg)
    exact receiveAs_idem w to h
  cases path <;> exact received _ _ _ _ member

private theorem recover_published (w : World) (source h : Id) :
    receiveAs w source (published w source h) = receiveAs w source h := by
  cases priv : w.privateAccount (w.account source.account) <;>
    by_cases own : w.account h.account = w.account source.account <;>
    simp [published, receiveAs, priv, own, World.canon]

private theorem recover_key {w : World} {keys xs : List Nat} {e : Entry w} {past : List (Send w)}
    {p : Position} (path : Path w keys xs e past p) (g : Id) :
    ((representative w p g).map (published w p.reached)).map (receiveAs w p.reached) =
      representative w p g := by
  cases found : representative w p g with
  | none => rfl
  | some h =>
    have selected := (probe_select w p g).trans found
    simp [recover_published, path_normal path (List.mem_of_find?_eq_some selected)]

private theorem path_unique {w : World} {keys xs : List Nat} {e : Entry w}
    {past : List (Send w)} {p q : Position} (left : Path w keys xs e past p)
    (right : Path w keys xs e past q) : p = q := by
  induction left generalizing q with
  | start => cases right; rfl
  | next prev s live scope ih =>
    cases right with
    | next other => rw [ih other]

private theorem path_suffix {w : World} {keys xs : List Nat} {e : Entry w}
    {newer past : List (Send w)} {p : Position} (path : Path w keys xs e (newer ++ past) p) :
    ∃ q, Path w keys xs e past q := by
  induction newer generalizing p with
  | nil => exact ⟨_, path⟩
  | cons s rest ih =>
    cases path with
    | next prev => exact ih prev

/-- The all-success words from an ordinary root are exactly the extensions
    admitted by the earlier path semantics. Inputs here are in execution order. -/
theorem send_trace_iff_path {w : World} {keys xs : List Nat} {root : Id} {sig : Signers w}
    {past : List (Send w)} {p : Position} (path : Path w keys xs (.root root sig) past p)
    (future : List (Send w)) :
    observe (sends w) p future = List.replicate future.length (.ok ()) ↔
      ∃ final, Path w keys xs (.root root sig) (future.reverse ++ past) final := by
  induction future generalizing past p with
  | nil => exact ⟨fun _ => ⟨p, path⟩, fun _ => rfl⟩
  | cons s rest ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    by_cases ok : ValidSend w p s
    · have next := Path.next path s ok trivial
      simpa only [observe, sends, if_pos ok, List.length_cons, List.replicate_succ, List.cons.injEq,
        true_and] using ih next
    · constructor
      · intro word
        simp [observe, sends, ok, List.replicate_succ] at word
      · rintro ⟨_, later⟩
        obtain ⟨_, step⟩ := path_suffix (newer := rest.reverse) later
        cases step with
        | next prev _ valid _ => exact (ok (path_unique prev path ▸ valid)).elim

private theorem openings_from_decisions {w : World} {p q : Position} (reached : p.reached = q.reached)
    (same : ∀ s, ValidSend w p s ↔ ValidSend w q s) : SameOpenings w p.opened q.opened := by
  intro a
  by_cases fixed : w.account a = a
  · simp [known, fixed]
  · apply Bool.eq_iff_iff.mpr
    rw [← opening_test w p a fixed, ← opening_test w q a fixed, reached, same]

/-- After the same promoted delivery, the registered addresses completely
    characterize all future grant-routing decisions, even without a public relay. -/
theorem promoted_history_quotient (w : World) (p q : Position) (s : Send w) (promoted : s.kind = .promoted) :
    Bisimilar (sends w) (sends w) (advance w p s) (advance w q s) ↔
      SameOpenings w (advance w p s).opened (advance w q s).opened := by
  constructor
  · intro all
    apply openings_from_decisions (p := advance w p s) (q := advance w q s) rfl
    intro next
    rw [← observes_one, ← observes_one, (bisimilar_iff_observations.mp all) [next]]
  · intro opened
    refine ⟨SameFuture w, future_bisimulation w, ⟨rfl, rfl⟩, opened, ?_, advance_known w p s,
      advance_known w q s⟩
    intro g
    simp only [representative, advance, receive, rawAfter, matchedSeed, sentGrants, promoted]

/-- With the reached actor and incoming sender fixed, two accepted histories
    have the same future send decisions exactly when registrations and the
    selected grant presentations agree. A declared public relay makes words
    of length at most two a complete family of distinguishing tests. -/
theorem grant_history_quotient {w : World} {kl kr xl xr : List Nat} {rl rr : Id} {sl sr : Signers w}
    {hl hr : List (Send w)} {p q : Position}
    (left : Path w kl xl (.root rl sl) hl p) (right : Path w kr xr (.root rr sr) hr q)
    (reached : p.reached = q.reached) (sender : p.ctx.sender = q.ctx.sender)
    (relay : Id) (pub : w.publicActor relay = true) :
    let c := sends w
    (Bisimilar c c p q ↔ SameOpenings w p.opened q.opened ∧
      ∀ g, representative w p g = representative w q g) ∧
    (Bisimilar c c p q ↔ Observation.Through c c 2 p q) := by
  have depth (all : Bisimilar (sends w) (sends w) p q) :=
    (Observation.bisimilar_iff_all_depths.mp all) 2
  have recover (words : Observation.Through (sends w) (sends w) 2 p q) :
      SameOpenings w p.opened q.opened ∧ ∀ g, representative w p g = representative w q g := by
    constructor
    · apply openings_from_decisions reached
      intro s
      rw [← observes_one, ← observes_one, words [s] (by simp)]
    · intro g
      have exposed : (representative w p g).map (published w p.reached) =
          (representative w q g).map (published w q.reached) := by
        apply Option.ext
        intro name
        change _ = some name ↔ _ = some name
        rw [← relay_test w p relay g name pub, ← relay_test w q relay g name pub, reached, words _ (by simp)]
      calc
        representative w p g = _ := (recover_key left g).symm
        _ = _ := by rw [exposed, reached]
        _ = _ := recover_key right g
  have sound (eq : SameOpenings w p.opened q.opened ∧ ∀ g, representative w p g = representative w q g) :
      Bisimilar (sends w) (sends w) p q :=
    ⟨SameFuture w, future_bisimulation w, ⟨reached, sender⟩, eq.1, eq.2, path_known left, path_known right⟩
  exact ⟨⟨fun all => recover (depth all), sound⟩, ⟨depth, fun words => sound (recover words)⟩⟩

inductive GrantQuery (w : World) where
  | inspect
  | send (s : Send w)

/-- The guest's receive input includes the effective grant set. Inspection
    reads that field locally and leaves the execution position unchanged. -/
def guestGrants (w : World) : Coalgebra (GrantQuery w) (List Id) Unit Position
  | p, .inspect => .ok (p.ctx.grants, p)
  | p, .send s => (sends w p s).map fun result => ([], result.2)

private theorem guest_send (w : World) (p : Position) (s : Send w) :
    observe (guestGrants w) p [.send s] = [.ok []] ↔ ValidSend w p s := by
  by_cases ok : ValidSend w p s <;> simp [observe, guestGrants, sends, ok, Except.map]

/-- With local grant inspection, the exact effective set and the registered
    addresses classify all future observations. Single queries suffice. -/
theorem guest_grant_quotient {w : World} {kl kr xl xr : List Nat} {rl rr : Id} {sl sr : Signers w}
    {hl hr : List (Send w)} {p q : Position}
    (left : Path w kl xl (.root rl sl) hl p) (right : Path w kr xr (.root rr sr) hr q)
    (reached : p.reached = q.reached) (sender : p.ctx.sender = q.ctx.sender) :
    let c := guestGrants w
    (Bisimilar c c p q ↔ SameOpenings w p.opened q.opened ∧ p.ctx.grants = q.ctx.grants) ∧
    (Bisimilar c c p q ↔ Observation.Through c c 1 p q) := by
  let R := fun (a b : Position) => SameFuture w a b ∧ a.ctx.grants = b.ctx.grants
  have step : Bisimulation (guestGrants w) (guestGrants w) R := by
    intro a b related query
    cases query with
    | inspect => exact ⟨related.2, related⟩
    | send s =>
      obtain ⟨valid, grants, next⟩ := advance_same related.1 s
      by_cases ok : ValidSend w b s <;> simp [guestGrants, sends, valid, ok, Except.map, Match, R, grants, next]
  have depth (all : Bisimilar (guestGrants w) (guestGrants w) p q) :=
    (Observation.bisimilar_iff_all_depths.mp all) 1
  have recover (words : Observation.Through (guestGrants w) (guestGrants w) 1 p q) :
      SameOpenings w p.opened q.opened ∧ p.ctx.grants = q.ctx.grants := by
    constructor
    · apply openings_from_decisions reached
      intro s
      rw [← guest_send, ← guest_send, words [.send s] (by simp)]
    · simpa [observe, guestGrants] using words [.inspect] (by simp)
  have sound (eq : SameOpenings w p.opened q.opened ∧ p.ctx.grants = q.ctx.grants) :
      Bisimilar (guestGrants w) (guestGrants w) p q := by
    refine ⟨R, step, ⟨⟨reached, sender⟩, eq.1, ?_, path_known left, path_known right⟩, eq.2⟩
    intro g
    simp only [representative, reached, eq.2]
  exact ⟨⟨fun all => recover (depth all), sound⟩, ⟨depth, fun words => sound (recover words)⟩⟩

section HistoryExamples

-- The hybrid execution's ordinary public root declares both verified presentations of the same grant.
private def aliasSigners : Signers ew := { evidence with
  declaredPrivate := [nativeId 101, nativeId 102]
  verified := by intro g hg; simp at hg; rcases hg with rfl | rfl <;> decide }

private def aliasRoot : Entry ew := .root ⟨8, 7⟩ aliasSigners
private def aliasStart := receive ew aliasRoot.to aliasRoot.sender preopened (aliasRoot.raw ew)
private theorem alias_start_path : Path ew [2] preopened aliasRoot [] aliasStart := by
  apply Path.start
  · rfl
  · intro g hg
    change g ∈ [nativeId 30, nativeId 101, nativeId 102, nativeId 101, nativeId 102] at hg
    simp at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro payer recipient amount eq
    cases eq

private def toRouter (asks : List Id) : Send ew := {relay with kind := .sync asks [] canonicalPresentation}
private def heldAtRouter (asks : List Id) := advance ew aliasStart (toRouter asks)
private theorem router_history (asks : List Id) (ok : attachmentsOK ew aliasStart (toRouter asks) = true) :
    Path ew [2] preopened aliasRoot [toRouter asks] (heldAtRouter asks) :=
  .next alias_start_path _ ⟨⟨rfl, rfl⟩, rfl, ok, rfl⟩ trivial

private abbrev a101 := nativeId 101
private abbrev a102 := nativeId 102
private abbrev holds101 := heldAtRouter [a101]
private abbrev holds102 := heldAtRouter [a102]
private abbrev holdsBoth := heldAtRouter [a101, a102]

private theorem opens_101_102 : SameOpenings ew holds101.opened holds102.opened := by
  intro a
  change known ew [8, 101, 101, 102, 104] a = known ew [8, 102, 101, 102, 104] a
  simp [known, or_left_comm, or_comm, or_assoc]

/-- The non-selected spelling can be forgotten even when it was requested
    literally. Both private router states come from the same public entry. -/
theorem redundant_alias_bisimilar :
    holds101.ctx.grants = [a101] ∧ holdsBoth.ctx.grants = [a101, a102] ∧
    select ew holdsBoth a102 = some a101 ∧ Bisimilar (sends ew) (sends ew) holds101 holdsBoth ∧
    ¬ Bisimilar (guestGrants ew) (guestGrants ew) holds101 holdsBoth := by
  refine ⟨rfl, rfl, rfl, (grant_history_quotient (router_history [a101] rfl)
    (router_history [a101, a102] rfl) rfl rfl ⟨9, 7⟩ rfl).1.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a
    change known ew [8, 101, 101, 102, 104] a = known ew [8, 101, 102, 101, 102, 104] a
    simp [known, or_left_comm, or_comm, or_assoc]
  · intro g
    change ([a101] : List Id).find? (fun h => decide (ew.canon h = ew.canon g)) =
      ([a101, a102] : List Id).find? (fun h => decide (ew.canon h = ew.canon g))
    by_cases eq : ew.canon a101 = ew.canon g <;> simp [eq, show ew.canon a102 = ew.canon a101 from rfl]
  · intro same
    have lists := ((guest_grant_quotient (router_history [a101] rfl)
      (router_history [a101, a102] rfl) rfl rfl).1.mp same).2
    exact (by decide : [a101] ≠ [a101, a102]) lists

-- A noncanonical held spelling in this fixture is already registered and is
-- forwarded as received, except when the wire uses the sender's own address.
private theorem single_openings (p : Position) (s : Send ew) (h : Id) (single : p.ctx.grants = [h])
    (knownHeld : known ew p.opened h.account = true) (alias_ : ew.privateAccount h.account = false) :
    SameOpenings ew (openedAfter ew p s) (s.beforeDelivery ++ s.from_.account :: (atSend p s).opened) := by
  have old (g : Id) (mem : g ∈ sentGrants ew p s) :
      g.account = s.from_.account ∨ known ew (atSend p s).opened g.account = true := by
    cases k : s.kind with
    | promoted => simp [sentGrants, k] at mem
    | sync asks seeds present =>
      simp only [sentGrants, k] at mem
      obtain ⟨held, picked, rfl⟩ := List.mem_map.mp mem
      obtain ⟨ask, _, found⟩ := List.mem_filterMap.mp picked
      have member := (selected found).1
      change held ∈ p.ctx.grants at member
      obtain rfl := List.mem_singleton.mp (single ▸ member)
      have registered : known ew (atSend p s).opened held.account = true := by
        simp [atSend, known_append, knownHeld]
      unfold wire
      split
      · split
        · exact .inl rfl
        · simp [alias_, registered]
      · exact .inr registered
  intro a
  have already : a ∈ (sentGrants ew p s).map Id.account →
      a = s.from_.account ∨ ew.account a = a ∨ a ∈ (atSend p s).opened := by
    intro member
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp member
    exact (old g hg).imp_right decide_eq_true_eq.mp
  apply Bool.eq_iff_iff.mpr
  simp only [known, openedAfter, decide_eq_true_eq, List.mem_append, List.mem_cons]
  by_cases emitted : a ∈ (sentGrants ew p s).map Id.account
  · rcases already emitted with from_ | fixed | prior <;> simp [*]
  · simp [emitted, or_assoc]

private theorem same_first_send : Observation.Through (sends ew) (sends ew) 1 holds101 holds102 := by
  apply (Observation.through_succ _ _ 0 _ _).mpr
  intro s
  have before := openings_prefix opens_101_102 s.beforeSend
  have afterLeft := single_openings holds101 s a101 rfl rfl rfl
  have afterRight := single_openings holds102 s a102 rfl rfl rfl
  have after : SameOpenings ew (openedAfter ew holds101 s) (openedAfter ew holds102 s) := by
    intro a
    rw [afterLeft a, afterRight a]
    exact openings_prefix (openings_prefix before [s.from_.account]) s.beforeDelivery a
  have accepts (g : Id) : (select ew (atSend holds101 s) g).isSome =
      (select ew (atSend holds102 s) g).isSome := by
    rw [select_eq ew _ (heldKnown_atSend (path_known (router_history [a101] rfl)) s),
      select_eq ew _ (heldKnown_atSend (path_known (router_history [a102] rfl)) s)]
    change (if true && !known ew (s.beforeSend ++ holds101.opened) g.account then none
      else ([a101] : List Id).find? (fun h => decide (ew.canon h = ew.canon g))).isSome = _
    rw [before g.account]
    by_cases reg : known ew (s.beforeSend ++ holds102.opened) g.account = true <;>
      by_cases key : ew.canon a101 = ew.canon g <;>
      simp [atSend, representative, show holds102.ctx.grants = [a102] from rfl,
        show ew.privateAccount (ew.account holds102.reached.account) = true from rfl,
        show ew.canon a102 = ew.canon a101 from rfl, reg, key]
  have att : attachmentsOK ew holds101 s = attachmentsOK ew holds102 s := by
    cases k : s.kind <;> simp [attachmentsOK, k, accepts]
  have valid := valid_congr (show SameControl holds101 holds102 from ⟨rfl, rfl⟩) before after att
  by_cases ok : ValidSend ew holds102 s <;> simp [sends, valid, ok, Match, Observation.through_zero]

private abbrev toPublic := handoff ew holds101.reached ⟨9, 7⟩ (nativeId 1)
private abbrev ask101 := handoff ew ⟨9, 7⟩ ⟨9, 7⟩ a101

/-- A private router holding either spelling can deliver the same funded debit.
    Every single send has the same decision. A public handoff and a literal
    request for 101 suffice to distinguish the two histories. -/
theorem two_sends_necessary :
    let debit := handoff ew holds101.reached (nativeId 1) (nativeId 1)
    let transferAt := fun p => native 10 1 id 5 ((advance ew p debit).ctx, .transfer 8 ⟨5, by decide⟩)
    Path ew [2] preopened aliasRoot [debit, toRouter [a101]] (advance ew holds101 debit) ∧
    Path ew [2] preopened aliasRoot [debit, toRouter [a102]] (advance ew holds102 debit) ∧
    transferAt holds101 = .ok (.asyncCredit (nativeId 8) 5, 0) ∧
    transferAt holds102 = .ok (.asyncCredit (nativeId 8) 5, 0) ∧
    Observation.Through (sends ew) (sends ew) 1 holds101 holds102 ∧
    (advance ew holds101 toPublic).ctx.grants = [a101] ∧ (advance ew holds102 toPublic).ctx.grants = [a102] ∧
    observe (sends ew) holds101 [toPublic, ask101] = [.ok (), .ok ()] ∧
    observe (sends ew) holds102 [toPublic, ask101] = [.ok (), .error ()] ∧
    observe (sends ew) holds102 [toPublic, handoff ew ⟨9, 7⟩ ⟨9, 7⟩ a102] = [.ok (), .ok ()] := by
  exact ⟨.next (router_history _ rfl) _ ⟨⟨rfl, trivial⟩, rfl, rfl, rfl⟩ trivial,
    .next (router_history _ rfl) _ ⟨⟨rfl, trivial⟩, rfl, rfl, rfl⟩ trivial,
    rfl, rfl, same_first_send, rfl, rfl, rfl, rfl, rfl⟩

private abbrev registeredCut : Send ew := {cut with beforeDelivery := [103]}
private abbrev afterRegistration := advance ew initial registeredCut

/-- Both promotions carry zero grants. Registering alias 103 changes whether
    a later grant-free delivery to 103 succeeds. Once that same opening is
    supplied on both paths, all future send decisions agree again. -/
theorem opening_outlives_grants :
    let toAlias := openingTest ew afterCut.reached 103
    let supplied := {toAlias with beforeDelivery := [103]}
    Path ew [2] preopened exampleRoot [cut] afterCut ∧
    Path ew [2] preopened exampleRoot [registeredCut] afterRegistration ∧
    afterCut.ctx.grants = [] ∧ afterRegistration.ctx.grants = [] ∧
    observe (sends ew) afterCut [toAlias] = [.error ()] ∧
    observe (sends ew) afterRegistration [toAlias] = [.ok ()] ∧
    observe (sends ew) afterCut [supplied] = [.ok ()] ∧
    observe (sends ew) afterRegistration [supplied] = [.ok ()] ∧
    Bisimilar (sends ew) (sends ew) (advance ew afterCut supplied) (advance ew afterRegistration supplied) := by
  refine ⟨cut_path, .next initial_path registeredCut ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ trivial,
    rfl, rfl, rfl, rfl, rfl, rfl, (promoted_history_quotient _ _ _ _ rfl).mpr ?_⟩
  intro a
  change known ew [103, 9, 8, 101, 102, 104] a = known ew [103, 9, 103, 8, 101, 102, 104] a
  simp [known, or_left_comm, or_comm, or_assoc]

end HistoryExamples

end Authority

end Actor
end LEE
