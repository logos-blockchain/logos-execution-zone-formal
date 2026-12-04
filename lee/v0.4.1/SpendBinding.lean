/-!
# Binding private spends to ledger objects in LEE v0.4.1

Sibling paths are leaf-first. The verifier consumes one low position bit per
sibling and rejects leftover high bits. The digest constructors represent the
ideal-hash interpretation of a zero padding leaf, a hashed commitment, and a
hash of two digests. Positions are naturals, extending the release's u64 domain.
-/
namespace LEE.SpendBinding

structure Account where
  nonce : Nat := 0
  data : List UInt8 := []
  deriving DecidableEq

structure Body where
  from_ : Nat × Nat
  to : Nat × Nat
  payload : List UInt8
  deriving DecidableEq

inductive Commitment where
  | account (owner : Nat) (version : Account)
  | clear (body : Body)
  | sealed_ (body : Body) (rho : Nat)
  | dummy (value : Nat)
  deriving DecidableEq

def publication (body : Body) : Option Nat → Commitment
  | none => .clear body
  | some rho => .sealed_ body rho

inductive Digest where
  | empty
  | leaf (c : Commitment)
  | node (left right : Digest)
  deriving DecidableEq

/-- An occupied leaf hashes its commitment. Unoccupied slots in the tagged
    tree have the zero digest. Growth embeds old leaves at the same indices. -/
def tree (leaves : List Commitment) (start : Nat) : Nat → Digest
  | 0 => match leaves[start]? with
    | none => .empty
    | some c => .leaf c
  | depth + 1 => .node (tree leaves start depth) (tree leaves (start + 2^depth) depth)

private def parent {D E : Type} (join : D → D → E) (position : Nat) (value sibling : D) : E :=
  if position % 2 = 0 then join value sibling else join sibling value

private def ascend {D : Type} (join : D → D → D) (position : Nat) (value : D) : List D → Option D
  | [] => if position = 0 then some value else none
  | sibling :: rest => ascend join (position / 2) (parent join position value sibling) rest

def verify (c : Commitment) (position : Nat) (path : List Digest) : Option Digest :=
  ascend Digest.node position (.leaf c) path

private theorem ascend_fits {D : Type} (join : D → D → D) (position : Nat) (value : D) (path : List D) :
    (ascend join position value path).isSome = true ↔ position < 2^path.length := by
  induction path generalizing position value with
  | nil => by_cases zero : position = 0 <;> simp [ascend, zero] <;> omega
  | cons sibling rest ih => simp only [ascend, ih, List.length_cons, Nat.pow_succ]; omega

theorem verify_iff_position_fits (c : Commitment) (position : Nat) (path : List Digest) :
    (verify c position path).isSome = true ↔ position < 2^path.length :=
  ascend_fits ..

-- Read directions from the root for an independent specification of a leaf index.
private def directions (position : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => directions (position / 2) n ++ [decide (position % 2 ≠ 0)]

private theorem length_dirs (p n : Nat) : (directions p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [directions, ih]

private def index : List Bool → Nat
  | [] => 0
  | right :: rest => (if right then 2^rest.length else 0) + index rest

private theorem index_snoc (bits : List Bool) (b : Bool) :
    index (bits ++ [b]) = 2 * index bits + (if b then 1 else 0) := by
  induction bits with
  | nil => cases b <;> rfl
  | cons head tail ih =>
    cases head <;> simp [index, ih, Nat.pow_succ] <;> omega

private def follow (value : Digest) : List Bool → Option Digest
  | [] => some value
  | right :: rest => match value with
    | .node l r => follow (if right then r else l) rest
    | _ => none

private theorem follow_append (value : Digest) (xs ys : List Bool) :
    follow value (xs ++ ys) = (follow value xs).bind (fun v => follow v ys) := by
  induction xs generalizing value with
  | nil => rfl
  | cons b rest ih => cases value <;> simp [follow, ih]

private theorem tree_lookup {leaves : List Commitment} {depth start : Nat} {bits : List Bool} {c : Commitment}
    (hit : follow (tree leaves start depth) bits = some (.leaf c)) :
    bits.length = depth ∧ leaves[start + index bits]? = some c := by
  induction depth generalizing start bits with
  | zero =>
    cases slot : leaves[start]? <;> cases bits <;>
      simp [tree, slot, follow] at hit <;> simp_all [index]
  | succ depth ih =>
    cases bits with
    | nil => simp [tree, follow] at hit
    | cons b rest =>
      cases b with
      | false =>
        obtain ⟨len, atLeaf⟩ := ih (start := start) (bits := rest) (by simpa [tree, follow] using hit)
        simp [len, index, atLeaf]
      | true =>
        obtain ⟨len, atLeaf⟩ := ih (start := start + 2^depth) (bits := rest) (by simpa [tree, follow] using hit)
        simpa [index, len, Nat.add_assoc] using And.intro (congrArg Nat.succ len) atLeaf

/-- A concrete interpretation can use the release hash functions. The leaf
    operation includes encoding a commitment and hashing its bytes. -/
structure Hashing (D : Type) where
  padding : D
  leaf : Commitment → D
  node : D → D → D

inductive HashInput (D : Type) where
  | padding
  | leaf (c : Commitment)
  | node (left right : D)
  deriving DecidableEq

def HashInput.eval {D : Type} (h : Hashing D) : HashInput D → D
  | .padding => h.padding
  | .leaf c => h.leaf c
  | .node l r => h.node l r

def Digest.eval {D : Type} (h : Hashing D) : Digest → D
  | .empty => h.padding
  | .leaf c => h.leaf c
  | .node l r => h.node (l.eval h) (r.eval h)

private def rootInput {D : Type} (h : Hashing D) : Digest → HashInput D
  | .empty => .padding
  | .leaf c => .leaf c
  | .node l r => .node (l.eval h) (r.eval h)

private theorem eval_root {D : Type} (h : Hashing D) (t : Digest) :
    (rootInput h t).eval h = t.eval h := by cases t <;> rfl

def treeInputs {D : Type} (h : Hashing D) : Digest → List (HashInput D)
  | .node l r => .node (l.eval h) (r.eval h) :: (treeInputs h l ++ treeInputs h r)
  | t => [rootInput h t]

private theorem root_used {D : Type} (h : Hashing D) (t : Digest) :
    rootInput h t ∈ treeInputs h t := by cases t <;> simp [treeInputs, rootInput]

private theorem subtree_uses {D : Type} (h : Hashing D) {root part : Digest} {bits : List Bool}
    (found : follow root bits = some part) {i : HashInput D} (used : i ∈ treeInputs h part) :
    i ∈ treeInputs h root := by
  induction bits generalizing root with
  | nil => cases found; exact used
  | cons b rest ih =>
    cases root with
    | empty | leaf => cases found
    | node l r =>
      cases b with
      | false => exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (ih (root := l) found)))
      | true => exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (ih (root := r) found)))

/-- Inputs to the evaluations along the submitted branch, from leaf to root. -/
def proofInputs {D : Type} (h : Hashing D) (position : Nat) (input : HashInput D) :
    List D → List (HashInput D)
  | [] => [input]
  | s :: rest => input :: proofInputs h (position / 2) (parent HashInput.node position (input.eval h) s) rest

private theorem first_used {D : Type} (h : Hashing D) (p : Nat) (i : HashInput D) (ss : List D) :
    i ∈ proofInputs h p i ss := by cases ss <;> simp [proofInputs]

def checkPath {D : Type} (h : Hashing D) (c : Commitment) (p : Nat) (ss : List D) : Option D :=
  ascend h.node p (h.leaf c) ss

private theorem checked_branch {D : Type} {h : Hashing D} {root : Digest} {p : Nat} {v : HashInput D} {ss : List D}
    (ok : ascend h.node p (v.eval h) ss = some (root.eval h))
    (separate : ∀ x ∈ proofInputs h p v ss, ∀ y ∈ treeInputs h root, x.eval h = y.eval h → x = y) :
    ∃ part, follow root (directions p ss.length) = some part ∧ rootInput h part = v ∧
      index (directions p ss.length) = p := by
  induction ss generalizing p v with
  | nil =>
    by_cases zero : p = 0
    · subst p
      have eq : v.eval h = root.eval h := by simpa [ascend] using ok
      exact ⟨root, rfl, (separate _ (by simp [proofInputs]) _ (root_used h root)
        (eq.trans (eval_root h root).symm)).symm, rfl⟩
    · simp [ascend, zero] at ok
  | cons sibling rest ih =>
    let next := parent HashInput.node p (v.eval h) sibling
    have evalNext : next.eval h = parent h.node p (v.eval h) sibling := by
      by_cases even : p % 2 = 0 <;> simp [next, parent, HashInput.eval, even]
    obtain ⟨part, down, head, pos⟩ := ih (p := p / 2) (v := next) (evalNext ▸ ok)
      (fun x used y orig => separate x (List.mem_cons_of_mem _ used) y orig)
    have reconstruct (child : Digest) (hit : follow root (directions p (rest.length + 1)) = some child)
        (same : v.eval h = child.eval h) : rootInput h child = v :=
      (separate _ (first_used ..) _ (subtree_uses h hit (root_used h child))
        (same.trans (eval_root h child).symm)).symm
    have number : index (directions p (rest.length + 1)) = p := by
      simp only [directions, index_snoc, pos]
      by_cases even : p % 2 = 0 <;> simp [even] <;> omega
    cases part with
    | empty | leaf => by_cases even : p % 2 = 0 <;> simp [rootInput, next, parent, even] at head
    | node l r =>
      by_cases even : p % 2 = 0
      · have hit : follow root (directions p (rest.length + 1)) = some l := by
          simp [directions, follow_append, down, follow, even]
        have children : l.eval h = v.eval h ∧ r.eval h = sibling := by
          simpa [rootInput, next, parent, even] using head
        exact ⟨l, hit, reconstruct l hit children.1.symm, number⟩
      · have hit : follow root (directions p (rest.length + 1)) = some r := by
          simp [directions, follow_append, down, follow, even]
        have children : l.eval h = sibling ∧ r.eval h = v.eval h := by
          simpa [rootInput, next, parent, even] using head
        exact ⟨r, hit, reconstruct r hit children.2.symm, number⟩

/-- A mismatched opening accepted under a concrete interpretation exhibits
    distinct inputs with equal output on the submitted branch and the actual
    tree. A match against padding witnesses a hash hitting its fixed value.
    No global injectivity assumption on a fixed-width hash is used. -/
theorem membership_or_collision {D : Type} (h : Hashing D) {log : List Commitment}
    {depth p : Nat} {c : Commitment} {ss : List D}
    (ok : checkPath h c p ss = some ((tree log 0 depth).eval h)) :
    (log[p]? = some c ∧ ss.length = depth) ∨
      ∃ x ∈ proofInputs h p (.leaf c) ss, ∃ y ∈ treeInputs h (tree log 0 depth),
        x ≠ y ∧ x.eval h = y.eval h := by
  classical
  by_cases bad : ∃ x ∈ proofInputs h p (.leaf c) ss, ∃ y ∈ treeInputs h (tree log 0 depth),
      x ≠ y ∧ x.eval h = y.eval h
  · exact .inr bad
  · have separate (x) (hx : x ∈ proofInputs h p (.leaf c) ss) (y) (hy : y ∈ treeInputs h (tree log 0 depth))
        (eq : x.eval h = y.eval h) : x = y :=
      Classical.byContradiction fun differ => bad ⟨x, hx, y, hy, differ, eq⟩
    obtain ⟨part, down, same, pos⟩ := checked_branch (v := .leaf c) ok separate
    cases part with
    | empty | node => cases same
    | leaf c' =>
      cases same
      obtain ⟨len, slot⟩ := tree_lookup down
      exact .inl ⟨by simpa [pos] using slot, by simpa [length_dirs] using len⟩

def symbolic : Hashing Digest := ⟨Digest.empty, Digest.leaf, Digest.node⟩

private theorem symbolic_separates {x y : HashInput Digest} (eq : x.eval symbolic = y.eval symbolic) : x = y := by
  cases x <;> cases y <;> simp_all [HashInput.eval, symbolic]

private theorem symbolic_eval (t : Digest) : t.eval symbolic = t := by
  induction t <;> simp_all [Digest.eval, symbolic]

/-- The path need not declare the tree's depth. A matching root binds the
    submitted depth and the occupied commitment at that exact index. -/
theorem membership_binds_position {log : List Commitment} {depth position : Nat}
    {c : Commitment} {path : List Digest} (ok : verify c position path = some (tree log 0 depth)) :
    log[position]? = some c ∧ path.length = depth := by
  have checked : checkPath symbolic c position path = some ((tree log 0 depth).eval symbolic) := by
    rw [symbolic_eval]; exact ok
  rcases membership_or_collision symbolic checked with bound | ⟨_, _, _, _, different, same⟩
  · exact bound
  · exact (different (symbolic_separates same)).elim

/-- Each admitted historical root comes from a prefix of this branch. Allowing
    any covering depth overapproximates the actual set of recorded roots. -/
def KnownRoot {D : Type} (h : Hashing D) (log : List Commitment) (digest : D) : Prop :=
  ∃ prefix_ suffix depth, log = prefix_ ++ suffix ∧ prefix_.length ≤ 2^depth ∧
    (tree prefix_ 0 depth).eval h = digest

def Member {D : Type} (h : Hashing D) (log : List Commitment) (c : Commitment) (position : Nat) (path : List D) : Prop :=
  ∃ digest, checkPath h c position path = some digest ∧ KnownRoot h log digest

private theorem known_append {D : Type} {h : Hashing D} {log : List Commitment} {digest : D}
    (known : KnownRoot h log digest) (extra : List Commitment) : KnownRoot h (log ++ extra) digest := by
  obtain ⟨prefix_, suffix, depth, rfl, covers, root⟩ := known
  exact ⟨prefix_, suffix ++ extra, depth, List.append_assoc .., covers, root⟩

private theorem member_append {D : Type} {h : Hashing D} {log : List Commitment} {c : Commitment}
    {p : Nat} {path : List D} (mem : Member h log c p path) (extra : List Commitment) :
    Member h (log ++ extra) c p path := by
  obtain ⟨digest, checked, known⟩ := mem
  exact ⟨digest, checked, known_append known extra⟩

/-- Both sides of the equal-output pair occur in the computations being
    compared. The tree is an earlier prefix that matches this proof's root. -/
def BranchCollision {D : Type} (h : Hashing D) (log : List Commitment)
    (c : Commitment) (p : Nat) (path : List D) : Prop :=
  ∃ prefix_ suffix depth, log = prefix_ ++ suffix ∧ prefix_.length ≤ 2^depth ∧
    checkPath h c p path = some ((tree prefix_ 0 depth).eval h) ∧
    ∃ x ∈ proofInputs h p (.leaf c) path, ∃ y ∈ treeInputs h (tree prefix_ 0 depth),
      x ≠ y ∧ x.eval h = y.eval h

theorem symbolic_no_branch_collision {log c p path} : ¬ BranchCollision symbolic log c p path := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, different, eq⟩
  exact different (symbolic_separates eq)

theorem historical_membership_or_collision {D : Type} {h : Hashing D} {log : List Commitment}
    {c : Commitment} {p : Nat} {path : List D} (mem : Member h log c p path) :
    log[p]? = some c ∨ BranchCollision h log c p path := by
  obtain ⟨digest, ok, prefix_, suffix, depth, rfl, covers, rfl⟩ := mem
  rcases membership_or_collision h ok with ⟨slot, _⟩ | conflict
  · exact .inl ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose).trans slot)
  · exact .inr ⟨prefix_, suffix, depth, rfl, covers, ok, conflict⟩

/-- Any historical symbolic opening authenticates its current physical leaf on this branch. -/
theorem symbolic_member_leaf {log c p path} (mem : Member symbolic log c p path) : log[p]? = some c :=
  (historical_membership_or_collision mem).resolve_right symbolic_no_branch_collision

/-- Initialization and update can name the same version. Only initialization
    may omit the membership proof of its fixed empty predecessor. -/
inductive AccountSpend (D : Type) where
  | init (owner : Nat) (anchor : D)
  | update (owner : Nat) (pre : Account) (position : Nat) (path : List D)

def AccountSpend.owner {D : Type} : AccountSpend D → Nat
  | .init owner _ | .update owner .. => owner

def AccountSpend.predecessor {D : Type} : AccountSpend D → Account
  | .init .. => {}
  | .update _ pre .. => pre

inductive Action (D : Type) where
  | account (a : AccountSpend D)
  | message (body : Body) (rho : Option Nat) (position : Nat) (path : List D)
  | dummy (seed : Nat) (anchor : D)

/-- Private actions spending a message have a padding output. A padding-only
    input uses its own nullifier domain and consumes no ledger object here. -/
inductive Resource where
  | accountVersion (owner : Nat) (pre : Account)
  | publicationAt (position : Nat)
  deriving DecidableEq

def Action.resource {D : Type} : Action D → Option Resource
  | .account a => some (.accountVersion a.owner a.predecessor)
  | .message _ _ p _ => some (.publicationAt p)
  | .dummy .. => none

/-- Field order mirrors the three domain-separated hash inputs in nullifier.rs. -/
inductive Preimage where
  | update (c : Commitment) (key : Nat)
  | message (key : Nat) (c : Commitment) (position : Nat)
  | dummy (seed : Nat)
  deriving DecidableEq

/-- Hash inputs in the tagged receiver lookup. Naturals name the underlying
    byte strings. The PDA variant includes the parent account and seed. -/
inductive ReceiverInput where
  | nullifierPublicKey (secret : Nat)
  | regular (publicKey viewingKey : Nat)
  | pda (parent seed publicKey viewingKey : Nat)
  | blinded (account opening : Nat)


/-- One matching witness, either at its canonical address or with an opening
    registered by that witness. The secret is the output of WitnessKind.nsk. -/
structure Receiver where
  secret : Nat
  viewingKey : Nat
  pda : Option (Nat × Nat)
  opening : Option Nat

def Receiver.canonicalInput (r : Receiver) (h : ReceiverInput → Nat) : ReceiverInput :=
  let pk := h (.nullifierPublicKey r.secret)
  match r.pda with
  | none => .regular pk r.viewingKey
  | some (parent, seed) => .pda parent seed pk r.viewingKey

def Receiver.presentationInput (r : Receiver) (h : ReceiverInput → Nat) : ReceiverInput :=
  match r.opening with
  | none => r.canonicalInput h
  | some opening => .blinded (h (r.canonicalInput h)) opening

def Receiver.inputs (r : Receiver) (h : ReceiverInput → Nat) : List ReceiverInput :=
  [r.presentationInput h, r.canonicalInput h, .nullifierPublicKey r.secret]

def KeyConflict (h : ReceiverInput → Nat) (r s : Receiver) : Prop :=
  ∃ x ∈ r.inputs h, ∃ y ∈ s.inputs h, x ≠ y ∧ h x = h y

/-- Across arbitrary witness lists, different keys resolving the same address
    exhibit an equal-output pair on those two address/key derivations. -/
theorem receiver_key_or_collision (h : ReceiverInput → Nat) (r s : Receiver)
    (address : h (r.presentationInput h) = h (s.presentationInput h)) :
    r.secret = s.secret ∨ KeyConflict h r s := by
  classical
  by_cases conflict : KeyConflict h r s
  · exact .inr conflict
  left
  have separate (x) (hx : x ∈ r.inputs h) (y) (hy : y ∈ s.inputs h) (eq : h x = h y) : x = y :=
    Classical.byContradiction fun ne => conflict ⟨x, hx, y, hy, ne, eq⟩
  have top := separate _ (by simp [Receiver.inputs]) _ (by simp [Receiver.inputs]) address
  have canonical : r.canonicalInput h = s.canonicalInput h := by
    cases pr : r.opening <;> cases ps : s.opening
    · simpa [Receiver.presentationInput, pr, ps] using top
    · cases kind : r.pda <;> simp [Receiver.presentationInput, Receiver.canonicalInput, pr, ps, kind] at top
    · cases kind : s.pda <;> simp [Receiver.presentationInput, Receiver.canonicalInput, pr, ps, kind] at top
    · have inner := (ReceiverInput.blinded.inj (by simpa [Receiver.presentationInput, pr, ps] using top)).1
      exact separate _ (by simp [Receiver.inputs]) _ (by simp [Receiver.inputs]) inner
  have pk : h (.nullifierPublicKey r.secret) = h (.nullifierPublicKey s.secret) := by
    cases rk : r.pda <;> cases sk : s.pda <;> simp [Receiver.canonicalInput, rk, sk] at canonical
    · exact canonical.1
    · exact canonical.2.2.1
  exact ReceiverInput.nullifierPublicKey.inj (separate _ (by simp [Receiver.inputs]) _ (by simp [Receiver.inputs]) pk)

/-- Supplies the stable keyAt used by the spend theorems on all presentations
    occurring in a history. Only derivations at the same address are compared. -/
theorem consistent_receiver_keys (h : ReceiverInput → Nat) (occurs : Receiver → Prop)
    (clean : ∀ r, occurs r → ∀ s, occurs s → h (r.presentationInput h) = h (s.presentationInput h) →
      ¬KeyConflict h r s) :
    ∃ keyAt : Nat → Nat, ∀ r, occurs r → keyAt (h (r.presentationInput h)) = r.secret := by
  classical
  let keyAt (address : Nat) :=
    if hit : ∃ r, occurs r ∧ h (r.presentationInput h) = address then hit.choose.secret else 0
  refine ⟨keyAt, ?_⟩
  intro r hr
  have hit : ∃ s, occurs s ∧ h (s.presentationInput h) = h (r.presentationInput h) := ⟨r, hr, rfl⟩
  simp only [keyAt, dif_pos hit]
  obtain ⟨hs, same⟩ := hit.choose_spec
  exact (receiver_key_or_collision h hit.choose r same).resolve_right (clean _ hs r hr same)

/-- The receiver key of a presentation. See consistent_receiver_keys for
    the binding condition that supplies this function across witnesses. -/
def Action.preimage {D : Type} (keyAt : Nat → Nat) : Action D → Preimage
  | .account a => .update (.account a.owner a.predecessor) (keyAt a.owner)
  | .message b rho p _ => .message (keyAt b.to.1) (publication b rho) p
  | .dummy seed _ => .dummy seed

def Admitted {D : Type} (h : Hashing D) (log : List Commitment) : Action D → Prop
  | .account (.init _ anchor) | .dummy _ anchor => KnownRoot h log anchor
  | .account (.update owner pre p path) => Member h log (.account owner pre) p path
  | .message b rho p path => Member h log (publication b rho) p path

def Action.conflict {D : Type} (h : Hashing D) (log : List Commitment) : Action D → Prop
  | .account (.update owner pre p path) => BranchCollision h log (.account owner pre) p path
  | .message b rho p path => BranchCollision h log (publication b rho) p path
  | _ => False

private theorem admitted_append {D : Type} {h : Hashing D} {log : List Commitment} {a : Action D}
    (ok : Admitted h log a) (extra : List Commitment) : Admitted h (log ++ extra) a := by
  cases a with
  | account input => cases input with
    | init => exact known_append ok extra
    | update => exact member_append ok extra
  | message => exact member_append ok extra
  | dummy => exact known_append ok extra

/-- Reconstruct the spend input from its semantic object and the ghost log of
    commitment openings. These are private witness data. -/
def resourcePreimage (keyAt : Nat → Nat) (log : List Commitment) : Resource → Option Preimage
  | .accountVersion owner pre => some (.update (.account owner pre) (keyAt owner))
  | .publicationAt p => do
    let c ← log[p]?
    let b ← match c with
      | .clear body | .sealed_ body _ => some body
      | _ => none
    return .message (keyAt b.to.1) c p

theorem spend_binds_resource {D : Type} {h : Hashing D} (keyAt : Nat → Nat) {log : List Commitment}
    {a : Action D} {r : Resource} (accepted : Admitted h log a) (object : a.resource = some r)
    (clean : ¬a.conflict h log) :
    resourcePreimage keyAt log r = some (a.preimage keyAt) := by
  cases a with
  | account input => cases object; rfl
  | dummy => cases object
  | message b rho pos path =>
    cases object
    have slot := (historical_membership_or_collision accepted).resolve_right clean
    cases rho <;> simp_all [resourcePreimage, Action.preimage, publication]

/-- If two admitted spends name the same object, any disagreement between
    their nullifiers has a witness on one of those two proofs. -/
theorem same_object_same_nullifier_or_collision {D N : Type} {h : Hashing D} (keyAt : Nat → Nat)
    (hash : Preimage → N) {log : List Commitment} {a b : Action D} {r : Resource}
    (va : Admitted h log a) (vb : Admitted h log b) (oa : a.resource = some r) (ob : b.resource = some r) :
    hash (a.preimage keyAt) = hash (b.preimage keyAt) ∨ a.conflict h log ∨ b.conflict h log := by
  classical
  by_cases ca : a.conflict h log
  · exact .inr (.inl ca)
  by_cases cb : b.conflict h log
  · exact .inr (.inr cb)
  have first := spend_binds_resource keyAt va oa ca
  have second := spend_binds_resource keyAt vb ob cb
  exact .inl (congrArg hash (Option.some.inj (first.symm.trans second)))

theorem init_update_same_nullifier {D N : Type} (keyAt : Nat → Nat) (hash : Preimage → N)
    (owner : Nat) (anchor : D) (position : Nat) (path : List D) :
    hash ((Action.account (.init owner anchor)).preimage keyAt) =
      hash ((Action.account (.update owner {} position path)).preimage keyAt) := rfl

structure State (N : Type) where
  log : List Commitment
  spent : List N

private def nullifier {D N : Type} (keyAt : Nat → Nat) (hash : Preimage → N) (a : Action D) :=
  hash (a.preimage keyAt)

/-- Only the nullifiers actually applied are inputs to a step. The additional
    commitments are arbitrary, covering selected note and publication appends.
    History lists newer batches first, retaining multiplicity within each. -/
inductive History {D N : Type} (h : Hashing D) (keyAt : Nat → Nat) (hash : Preimage → N) (initial : State N) :
    List (Action D) → State N → Prop where
  | start : History h keyAt hash initial [] initial
  | commit {past s} (prior : History h keyAt hash initial past s) (inputs : List (Action D)) (extra : List Commitment)
      (evidence : ∀ a ∈ inputs, Admitted h s.log a)
      (unique : (inputs.map (nullifier keyAt hash)).Nodup)
      (fresh : ∀ n ∈ inputs.map (nullifier keyAt hash), n ∉ s.spent) :
      History h keyAt hash initial (inputs ++ past)
        ⟨s.log ++ extra, inputs.map (nullifier keyAt hash) ++ s.spent⟩

private theorem history_facts {D N : Type} {h : Hashing D} {keyAt : Nat → Nat} {hash : Preimage → N}
    {initial final : State N} {trace : List (Action D)} (history : History h keyAt hash initial trace final) :
    (trace.map (nullifier keyAt hash)).Nodup ∧ (∀ a ∈ trace, Admitted h final.log a) ∧
      ∀ n ∈ trace.map (nullifier keyAt hash), n ∈ final.spent := by
  induction history with
  | start => simp
  | commit prior inputs extra evidence unique fresh ih =>
    obtain ⟨pastUnique, pastEvidence, spent⟩ := ih
    simp only [List.map_append]
    refine ⟨List.pairwise_append.mpr ⟨unique, pastUnique, ?_⟩, ?_, ?_⟩
    · intro n hn m hm same
      exact fresh n hn (same ▸ spent m hm)
    · intro a ha
      exact admitted_append ((List.mem_append.mp ha).elim (evidence a) (pastEvidence a)) extra
    · intro n hn
      exact List.mem_append.mpr ((List.mem_append.mp hn).imp_right (spent n))

private theorem nodup_if_bound {D N : Type} {h : Hashing D} {keyAt : Nat → Nat} {hash : Preimage → N}
    {initial final : State N} {trace : List (Action D)} (history : History h keyAt hash initial trace final)
    (clean : ∀ a ∈ trace, ¬a.conflict h final.log) : (trace.filterMap Action.resource).Nodup := by
  obtain ⟨unique, admitted, spent⟩ := history_facts history
  clear history spent
  induction trace with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨fresh, uniqueRest⟩ := List.nodup_cons.mp unique
    have tail := ih (fun b hb => clean b (List.mem_cons_of_mem _ hb)) uniqueRest
      (fun b hb => admitted b (List.mem_cons_of_mem _ hb))
    cases obj : a.resource with
    | none => simpa [List.filterMap_cons, obj] using tail
    | some r =>
      simp only [List.filterMap_cons, obj, List.nodup_cons]
      refine ⟨?_, tail⟩
      intro present
      obtain ⟨b, hb, sameObj⟩ := List.mem_filterMap.mp present
      have ha : a ∈ a :: rest := by simp
      have hbr := List.mem_cons_of_mem a hb
      have bound := same_object_same_nullifier_or_collision keyAt hash (admitted b hbr) (admitted a ha) sameObj obj
      exact fresh (List.mem_map.mpr ⟨b, hb, bound.resolve_right (fun conflict =>
        conflict.elim (clean b hbr) (clean a ha))⟩)

/-- Duplicate consumption on one accepted branch yields a conflicting
    evaluation on an applicable proof and historical tree. This theorem is
    parametric in both hash implementations and uses stable receiver keys. -/
theorem at_most_once_or_collision {D N : Type} {h : Hashing D} {keyAt : Nat → Nat} {hash : Preimage → N}
    {initial final : State N} {trace : List (Action D)} (history : History h keyAt hash initial trace final) :
    (trace.filterMap Action.resource).Nodup ∨ ∃ a ∈ trace, a.conflict h final.log := by
  classical
  by_cases bad : ∃ a ∈ trace, a.conflict h final.log
  · exact .inr bad
  · exact .inl (nodup_if_bound history (fun a ha conflict => bad ⟨a, ha, conflict⟩))

theorem at_most_once_per_object {N : Type} {keyAt : Nat → Nat} {hash : Preimage → N}
    {initial final : State N} {trace : List (Action Digest)} (history : History symbolic keyAt hash initial trace final) :
    (trace.filterMap Action.resource).Nodup := by
  apply nodup_if_bound history
  intro a _
  cases a with
  | account input => cases input <;> first | exact symbolic_no_branch_collision | exact id
  | message => exact symbolic_no_branch_collision
  | dummy => exact id

/-- Two publications of the very same clear or sealed body occupy different
    slots. Both spends can be admitted on one branch. An older proof for slot
    zero and a later proof for that slot can never both be consumed. -/
theorem repeated_publication_and_reanchoring (b : Body) (rho : Option Nat) (keyAt : Nat → Nat) :
    let c := publication b rho
    let old := Action.message (D := Digest) b rho 0 []
    let left : Action Digest := .message b rho 0 [.leaf c]
    let right : Action Digest := .message b rho 1 [.leaf c]
    let initial : State Preimage := ⟨[c], []⟩
    Admitted symbolic [c, c] left ∧ old.preimage keyAt = left.preimage keyAt ∧
      (∃ final, History symbolic keyAt id initial [right, old] final) ∧
      ¬ ∃ final, History symbolic keyAt id initial [left, old] final := by
  let c := publication b rho
  let old := Action.message (D := Digest) b rho 0 []
  let left : Action Digest := .message b rho 0 [.leaf c]
  let right : Action Digest := .message b rho 1 [.leaf c]
  let init : State Preimage := ⟨[c], []⟩
  have one : KnownRoot symbolic [c] (.leaf c) := ⟨[c], [], 0, rfl, by simp, rfl⟩
  have two : KnownRoot symbolic [c, c] (.node (.leaf c) (.leaf c)) := ⟨[c, c], [], 1, rfl, by simp, rfl⟩
  have oldOK : Admitted symbolic [c] old := ⟨_, rfl, one⟩
  have leftOK : Admitted symbolic [c, c] left := ⟨_, rfl, two⟩
  have rightOK : Admitted symbolic [c, c] right := ⟨_, rfl, two⟩
  refine ⟨leftOK, rfl, ?_, ?_⟩
  · have first : History symbolic keyAt id init [old] ⟨[c, c], [old.preimage keyAt]⟩ := by
      apply History.commit (History.start (initial := init)) [old] [c]
      · simpa using oldOK
      · simp
      · simp [init]
    refine ⟨_, History.commit first [right] [] (by simpa using rightOK) (by simp) ?_⟩
    simp [nullifier, old, right, Action.preimage]
  · rintro ⟨final, hist⟩
    have duplicate := at_most_once_per_object hist
    change ([Resource.publicationAt 0, .publicationAt 0] : List Resource).Nodup at duplicate
    simp at duplicate

end LEE.SpendBinding
