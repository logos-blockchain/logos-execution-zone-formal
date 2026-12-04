import ComponentPublicLedger

/-! # Settlement on the evolving resources needed to check the next attempt

Public actor data and five chain resources survive between attempts. The
state omits account signing metadata and stored publication bodies. A journal
contains only newly selected effects; a gate can reject but supplies no
replacement ledger. Selection and data updates reuse the public endpoint
machine, with its activation log retained until the journal has been chosen.
-/
set_option autoImplicit false
namespace LEE.Component.ResourceLedger

structure State (Addr Leaf Root Nf Key : Type) where
  data : PublicLedger.Ledger Addr
  leaves : List Leaf := []
  registered : List Leaf := []
  roots : List Root := []
  spent : List Nf := []
  bindings : Addr → Option Key := fun _ => none

structure Journal (Addr Leaf Nf Key : Type) where
  notes : List Leaf := []
  publications : List Leaf := []
  nullifiers : List Nf := []
  bindings : List (Addr × Key) := []

variable {Addr Leaf Root Nf Key F X Ev : Type}

/-- `List.lookup` selects the first supplied binding. Existing entries are
unchanged unless the selected journal explicitly names their address. -/
def commit [DecidableEq Addr] [DecidableEq Root] (rootOf : List Leaf → Root)
    (s : State Addr Leaf Root Nf Key) (cells : PublicLedger.Ledger Addr) (j : Journal Addr Leaf Nf Key) :
    State Addr Leaf Root Nf Key :=
  let leaves := s.leaves ++ (j.notes ++ j.publications)
  {data := cells, leaves, registered := j.notes ++ s.registered, roots := s.roots.insert (rootOf leaves),
   spent := j.nullifiers ++ s.spent, bindings := fun a => (j.bindings.lookup a).orElse (fun _ => s.bindings a)}

theorem first_binding [DecidableEq Addr] [DecidableEq Root] (rootOf : List Leaf → Root)
    (s : State Addr Leaf Root Nf Key) (cells : PublicLedger.Ledger Addr) (j : Journal Addr Leaf Nf Key)
    (a : Addr) (key : Key) (rest : List (Addr × Key)) (first : j.bindings = (a,key)::rest) :
    (commit rootOf s cells j).bindings a = some key := by simp [commit,first]

/-- The provisional main receipt contains the actual activation log. Only the
selected main consumes it. A proof fee commits its own journal; an external
charge has an empty journal but still records the new current root. -/
def advance [DecidableEq Addr] [DecidableEq Root] (rootOf : List Leaf → Root)
    (events : List X → List Ev) (main : List X → Journal Addr Leaf Nf Key)
    (fee : Journal Addr Leaf Nf Key) (s : State Addr Leaf Root Nf Key) :
    PublicLedger.Receipt Addr F X × PublicLedger.Ledger Addr →
      PublicLedger.Receipt Addr F Ev × State Addr Leaf Root Nf Key
  | (.main log,cells) => (.main (events log),commit rootOf s cells (main log))
  | (.proofFee e dst n,cells) => (.proofFee e dst n,commit rootOf s cells fee)
  | (.externalFee e,_) => (.externalFee e,commit rootOf s s.data {})
  | (.rejected e,_) => (.rejected e,s)

def step [DecidableEq Addr] [DecidableEq Root] (rootOf : List Leaf → Root)
    (charged : F → Bool) (target : X → Addr) (events : List X → List Ev)
    (main : List X → Journal Addr Leaf Nf Key) (fee : Journal Addr Leaf Nf Key)
    (s : State Addr Leaf Root Nf Key) (ctl : PublicLedger.Controls Addr F X)
    (trial : Part (Except F (List X × PublicLedger.Ledger Addr))) :
    Part (PublicLedger.Receipt Addr F Ev × State Addr Leaf Root Nf Key) :=
  (PublicLedger.step charged target id s.data ctl trial).map (advance rootOf events main fee s)

/-- A fixed external input determines its offered private word and candidate
journals. Admission, spend, binding and publication checks are recomputed on
the current resource state. The public-cell successor comes from the actual
endpoint on that state's data. -/
def wireMachine {A M O E Input : Type} [DecidableEq A] [DecidableEq M] [DecidableEq Addr] [DecidableEq Root]
    (rootOf : List Leaf → Root) (side : A → Bool) (h : SideHandlers side true M O E (fun _ => Nat))
    (enc : PublicLedger.Encoding side Addr M O X) (diagnose : WireAttempt.Diagnostic A E → F)
    (charged : F → Bool) (events : List X → List Ev) (word : Input → WireAttempt.Word A M)
    (controls : State Addr Leaf Root Nf Key → Input → PublicLedger.Controls Addr F X)
    (main : Input → List X → Journal Addr Leaf Nf Key) (fee : Input → Journal Addr Leaf Nf Key) :
    Open Input (PublicLedger.Receipt Addr F Ev) Empty (State Addr Leaf Root Nf Key) := fun s i =>
  (step rootOf charged enc.target events (main i) (fee i) s (controls s i)
    (PublicLedger.endpoint side h enc.addresses diagnose enc.entry s.data (word i))).map Except.ok

/-- Every selected branch records its current root, including an external fee
whose journal is empty. In contrast, rejection does not even insert that root. -/
theorem accepted_root [DecidableEq Addr] [DecidableEq Root] (rootOf : List Leaf → Root)
    (charged : F → Bool) (target : X → Addr) (events : List X → List Ev)
    (main : List X → Journal Addr Leaf Nf Key) (fee : Journal Addr Leaf Nf Key)
    (s : State Addr Leaf Root Nf Key) (ctl trial out post)
    (ran : (out,post) ∈ step rootOf charged target events main fee s ctl trial) :
    match out with
    | .rejected _ => post = s
    | _ => rootOf post.leaves ∈ post.roots := by
  obtain ⟨⟨receipt,cells⟩,_,eq⟩ := (Part.mem_map_iff _).mp ran
  cases receipt <;> cases eq
  all_goals simp [commit]

end LEE.Component.ResourceLedger
