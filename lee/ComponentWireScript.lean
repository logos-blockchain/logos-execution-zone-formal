import ComponentWireAttempt
import ComponentSession

/-! The script endpoint possesses only its unread offered word. It emits the
next private token and compares each observed public emission with the next
offered public token. The public endpoint is ordinary actor saturation with
its errors injected into a shared vocabulary. -/
set_option autoImplicit false
namespace LEE.Component

open private Ready.Graph Ready.exchange_iff_pending from ComponentSession

/-- A pair of endpoints may use different local schedulers, provided each
endpoint's partial graph is its actual admitted finite burst. -/
theorem mem_interact_iff_localSchedulers {R W O E : Type} {T : Bool → Type}
    (p : Endpoints R W O E T) (ticks : Ready.Ticks T W O E) (admit : Ready.Admit T R W E)
    (spec : ∀ b q i ans, ans ∈ p b q i ↔ match admit b q i with
      | .error e => ans = .error e | .ok v => LocalRun (ticks b) v ans)
    (route : R → Bool) (s : PairState T) (r : R) (out) :
    out ∈ interact p route s r ↔ Ready.Pending ticks admit (route r) (.start r) s out :=
  mem_interact_iff.trans (Ready.exchange_iff_pending (p := p) (tick := ticks) (admit := admit) (by
    intro b q i ans
    cases e : admit b q i <;> simpa [e] using spec b q i ans))

namespace WireScript
variable {A M O E : Type} {S : A → Type}
open WireAttempt (Word)

inductive Cause (E : Type) where
  | handler (reason : E)
  | wire
  | credentials
  deriving DecidableEq, Repr

def publicCause : Failure E → Cause E
  | .handler e => .handler e
  | .protocol => .wire

def diagnosticCause (d : WireAttempt.Diagnostic A E) : Cause E :=
  match d.kind with
  | .handler _ e => .handler e
  | .missingSender | .invalidOrigin => .credentials
  | _ => .wire

def authentic (side : A → Bool) (d : Delivery A M) : Bool :=
  side d.target && d.sender.any (fun a => !side a)

abbrev P (A M : Type) := Port (Delivery A M)
abbrev X (A M O : Type) := Delivery A M × O
abbrev State (side : A → Bool) (M : Type) (S : A → Type) : Bool → Type
  | false => Word A M
  | true => SideState side true M S

def pair (side : A → Bool) (word : Word A M) (s : SideState side true M S) : PairState (State side M S)
  | false => word
  | true => s

def admitScript [DecidableEq A] [DecidableEq M] (w : Word A M) :
    Input (Request A M) (P A M) → Except (Cause E) (Word A M)
  | .start _ => .ok w
  | .incoming actual =>
    match actual,w with
    | .returned, (true,.returned) :: rest => .ok rest
    | .call d, (true,.call offered) :: rest =>
      if d.sender.isSome && decide (d = offered) then .ok rest else .error .wire
    | _, _ => .error .wire

def offer (side : A → Bool) (w : Word A M) : Tick (X A M O) (P A M) (Cause E) (Word A M) :=
  match w with
  | [] => .done []
  | (false,p) :: rest =>
    match p with
    | .call d => if authentic side d then .yield (.call d) rest else .fail .credentials
    | .returned => .yield .returned rest
  | (true,_) :: _ => .fail .wire

/-- The script's entire state is the unread suffix. The offered root value is
irrelevant; only the script itself receives the root on this private-root run. -/
def script [DecidableEq A] [DecidableEq M] (side : A → Bool) :
    Open (Input (Request A M) (P A M)) (Burst (P A M) (X A M O)) (Cause E) (Word A M) := fun w i =>
  Part.some <| (admitScript w i).bind fun v => match offer (E := E) (O := O) side v with
    | .done u => .ok (⟨[],none⟩,u)
    | .yield p u => .ok (⟨[],some p⟩,u)
    | .fail e => .error e
    | .next _ _ => .error .wire

def mapError {F G V : Type} (f : F → G) : Except F V → Except G V
  | .error e => .error (f e)
  | .ok v => .ok v

def mapTick {F G Y W T : Type} (f : F → G) : Tick Y W F T → Tick Y W G T
  | .done u => .done u | .next x u => .next x u | .yield p u => .yield p u | .fail e => .fail (f e)

private theorem prefix_map {F G Y W T : Type} (f : F → G) (xs : List Y)
    (v : Except F (Burst W Y × T)) : mapError f (prefixBurst xs v) = prefixBurst xs (mapError f v) := by
  cases v <;> rfl

theorem localRun_mapError {F G Y W T : Type} (f : F → G) (tick : T → Tick Y W F T) {q out} :
    LocalRun (fun q => mapTick f (tick q)) q out ↔ ∃ r, LocalRun tick q r ∧ mapError f r = out := by
  constructor
  · intro run
    induction run with
    | @done q u eq =>
      cases step : tick q <;> simp [mapTick,step] at eq
      subst u; exact ⟨_,.done step,rfl⟩
    | @yield q p u eq =>
      cases step : tick q <;> simp [mapTick,step] at eq
      obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,.yield step,rfl⟩
    | @fail q e eq =>
      cases step : tick q <;> simp [mapTick,step] at eq
      subst e; exact ⟨_,.fail step,rfl⟩
    | @next q x u out eq _ ih =>
      cases step : tick q <;> simp [mapTick,step] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨r,run,rfl⟩ := ih
      exact ⟨_,.next step run,prefix_map ..⟩
  · rintro ⟨r,run,rfl⟩
    induction run with
    | done e => exact .done (by simp [e,mapTick])
    | fail e => exact .fail (by simp [e,mapTick])
    | yield e => exact .yield (by simp [e,mapTick])
    | next e _ ih => rw [prefix_map]; exact .next (by simp [e,mapTick]) ih

def endpoints [DecidableEq A] [DecidableEq M] (side : A → Bool) (h : SideHandlers side true M O E S) :
    Endpoints (Request A M) (P A M) (X A M O) (Cause E) (State side M S)
  | false => script side
  | true => fun s i => Part.map (mapError publicCause) (saturate side true h s i)

def ticks [DecidableEq A] (side : A → Bool) (h : SideHandlers side true M O E S) :
    Ready.Ticks (State side M S) (P A M) (X A M O) (Cause E)
  | false => offer side
  | true => fun s => mapTick publicCause (localTick side true h s)

def admit [DecidableEq A] [DecidableEq M] (side : A → Bool) :
    Ready.Admit (State side M S) (Request A M) (P A M) (Cause E)
  | false => admitScript
  | true => fun s i => mapError publicCause (acceptInput side true s i)

private theorem graph [DecidableEq A] [DecidableEq M] (side : A → Bool) (h : SideHandlers side true M O E S)
    (b : Bool) (s : State side M S b) (i ans) :
    ans ∈ endpoints side h b s i ↔ match admit side b s i with
      | .error e => ans = .error e | .ok u => LocalRun (ticks side h b) u ans := by
  cases b with
  | false =>
    change ans ∈ script side s i ↔ _
    simp only [admit,script,Part.mem_some_iff]
    cases eq : admitScript (E := E) s i with
    | error e => rfl
    | ok w =>
      dsimp only
      rw [localRun_iff]
      simp only [ticks,Except.bind]
      cases w with
      | nil => rfl
      | cons hd tl =>
        rcases hd with ⟨b,p⟩
        cases b <;> cases p <;> (simp only [offer]; try rfl)
        rename_i d
        by_cases ok : authentic side d <;> simp [ok]
  | true =>
    simp only [endpoints,admit,Part.mem_map_iff]
    simp_rw [mem_saturate_iff]
    cases eq : acceptInput (E := E) side true s i with
    | error e => simp [mapError,eq_comm]
    | ok u => exact (localRun_mapError ..).symm

noncomputable def raw [DecidableEq A] [DecidableEq M] (side : A → Bool) (h : SideHandlers side true M O E S)
    (cells : SideCells side true S) (word : Word A M) (root : Request A M) :=
  interact (endpoints side h) (fun _ => false) (pair side word ⟨[],cells⟩) root

@[simp] theorem put_script (side : A → Bool) (w w' : Word A M) (s : SideState side true M S) :
    putSide (pair side w s) false w' = pair side w' s := by
  funext b
  cases b <;> simp [putSide,pair]

@[simp] theorem put_public (side : A → Bool) (w : Word A M) (s s' : SideState side true M S) :
    putSide (pair side w s) true s' = pair side w s' := by
  funext b
  cases b <;> simp [putSide,pair]

theorem raw_eq_eval [DecidableEq A] [DecidableEq M] (side : A → Bool)
    (h : SideHandlers side true M O E S) (cells : SideCells side true S) (word : Word A M) (root : Request A M) :
    raw side h cells word root = Machine.eval (Ready.step (ticks side h) (admit side))
      ⟨false,pair side word ⟨[],cells⟩⟩ := by
  apply Part.ext
  intro out
  rw [raw,mem_interact_iff_localSchedulers _ (ticks side h) (admit side) (by
    intro b q i ans; cases en : admit (E := E) side b q i <;> simpa [en] using graph side h b q i ans),Machine.mem_eval_iff]
  change Machine.Run (Ready.step (ticks side h) (admit side)) ⟨false,putSide (pair side word ⟨[],cells⟩) false word⟩ out ↔ _
  rw [put_script]

/-- The joint completion observer checks both public interfaces: neither unread
wire nor a suspended public callback counts as completed replay. -/
def observe (side : A → Bool) : Machine.Result (P A M) (X A M O) (Cause E) (PairState (State side M S)) →
    Except (Cause E) (List (X A M O) × SideCells side true S)
  | .error e => .error e
  | .ok (tr,s) =>
    if (s false).isEmpty && (s true).stack.isEmpty then .ok (tr.events,(s true).cells) else .error .wire

end WireScript
end LEE.Component
