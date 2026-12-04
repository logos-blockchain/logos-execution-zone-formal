import FlatWorkStack

/-! The private interpreter reads prediction rows in order of first entry to public
segments. Its saved rows contain the callbacks still owed to each suspended segment.
This cursor can be run with either unknown or supplied boundary tokens. -/
set_option autoImplicit false
namespace LEE.V041.FlatSplit
open WorkStack FlatWorkStack

structure Cursor where
  unopened : List (List Call)
  saved : List (List Call)
  deriving DecidableEq, Repr

inductive Advance : Cursor → Token → Cursor → Prop where
  | outward {row gs outer d} :
      Advance ⟨row :: gs, outer⟩ (.toPublic d) ⟨gs, row :: outer⟩
  | callback {d row gs outer} : FromPublic d →
      Advance ⟨gs, (d :: row) :: outer⟩ (.toPrivate d) ⟨gs, row :: outer⟩
  | closePublic {gs outer} : Advance ⟨gs, [] :: outer⟩ .endPublic ⟨gs, outer⟩
  | closePrivate {q} : Advance q .endPrivate q

inductive Walk : Cursor → List Token → Cursor → Prop where
  | nil {q} : Walk q [] q
  | cons {q k u w v} : Advance q k u → Walk u w v → Walk q (k :: w) v

theorem Walk.append {q u v x y} (first : Walk q x u) (second : Walk u y v) :
    Walk q (x ++ y) v := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

private theorem Advance.back {q r k t} (a : Advance q k t) (b : Advance r k t) : q = r := by
  cases a <;> cases b <;> rfl

/-- Reading a completed boundary backwards reconstructs every row, including an
empty row, and the callbacks belonging to each still-open outer segment. -/
theorem Walk.before_unique {q r w t} (a : Walk q w t) (b : Walk r w t) : q = r := by
  induction a generalizing r with
  | nil => cases b; rfl
  | cons step _ ih =>
    cases b with
    | cons other tail => cases ih tail; exact step.back other

/-- Add callbacks to an already open segment. With no open segment, only an
empty prefix is admissible. -/
private inductive Ambient : List Call → List (List Call) → List (List Call) → Prop where
  | none : Ambient [] [] []
  | row {cs r outer} : Ambient cs ((cs ++ r) :: outer) (r :: outer)

private theorem Ambient.split {cs ds a b} (whole : Ambient (cs ++ ds) a b) :
    ∃ u, Ambient cs a u ∧ Ambient ds u b := by
  cases b with
  | nil =>
    cases cs with
    | nil => cases whole; exact ⟨[], .none, .none⟩
    | cons => cases whole
  | cons r outer =>
    generalize eq : cs ++ ds = xs at whole
    cases whole
    subst xs
    exact ⟨_, by simpa [List.append_assoc] using
      (Ambient.row (cs := cs) (r := ds ++ r) (outer := outer)), .row⟩

private theorem Ambient.empty {a b} (e : Ambient [] a b) : a = b := by cases e <;> rfl

private theorem Ambient.callback {d a b gs} (e : Ambient [d] a b) (pub : FromPublic d) :
    Advance ⟨gs,a⟩ (.toPrivate d) ⟨gs,b⟩ := by cases e; exact .callback pub

private theorem from_inward {j d} (eq : crossing j = some (.inward d)) : FromPublic d := by
  cases j with
  | pub c =>
    obtain ⟨s,r,m⟩ := c
    cases s with
    | none => cases eq
    | some who => cases who <;> cases eq
  | priv c =>
    obtain ⟨s,r,m⟩ := c
    cases s with
    | none => cases eq
    | some who =>
      cases who with
      | hidden => cases eq
      | visible n => cases eq; exact ⟨n, rfl⟩

private theorem forest_walk (f : Forest) :
    ∀ {a b}, Ambient f.callbacks a b → ∀ gs,
      Walk ⟨f.groups ++ gs,a⟩ f.word ⟨gs,b⟩ := by
  induction f with
  | nil =>
    intro a b amb gs
    cases amb.empty
    exact .nil
  | cons j children rest hi hr =>
    intro a b amb gs
    cases e : crossing j with
    | none =>
      change Ambient (Forest.summary _).1 _ _ at amb
      simp only [Forest.summary, e] at amb
      obtain ⟨u,left,right⟩ := amb.split
      have run := (hi left (rest.groups ++ gs)).append (hr right gs)
      simpa [Forest.word, Forest.groups, Forest.summary, starts, stops, opening, e,
        List.append_assoc] using run
    | some c =>
      cases c with
      | outward d =>
        have later : Ambient rest.callbacks a b := by
          simpa [Forest.callbacks, Forest.summary, e] using amb
        have inside := hi (Ambient.row (cs := children.callbacks) (r := []) (outer := a))
          (rest.groups ++ gs)
        have child : Walk ⟨children.groups ++ (rest.groups ++ gs), children.callbacks :: a⟩
            children.word ⟨rest.groups ++ gs, [] :: a⟩ := by simpa using inside
        have body := Walk.cons (Advance.outward (d := d))
          (child.append (.cons .closePublic (hr later gs)))
        simpa [Forest.word, Forest.groups, Forest.callbacks, Forest.summary, starts, stops,
          opening, e, Crossing.start, Crossing.stop, List.append_assoc] using body
      | inward d =>
        have all : Ambient ([d] ++ (children.callbacks ++ rest.callbacks)) a b := by
          simpa [Forest.callbacks, Forest.summary, e] using amb
        obtain ⟨u,head,tail⟩ := all.split
        obtain ⟨v,left,right⟩ := tail.split
        have body := Walk.cons (head.callback (from_inward e))
          ((hi left (rest.groups ++ gs)).append (.cons .closePrivate (hr right gs)))
        simpa [Forest.word, Forest.groups, Forest.summary, starts, stops, opening, e,
          Crossing.start, Crossing.stop, List.append_assoc] using body

abbrev Consumes (groups : List (List Call)) (w : List Token) :=
  Walk ⟨groups, []⟩ w ⟨[], []⟩

theorem accepted_consumes {h r m s t gs w u v}
    (accepted : Accepted h r m s t gs w u v) : Consumes gs w := by
  obtain ⟨f,roots,run,rfl,rfl⟩ := private_root_flat_iff_forest.mp accepted
  have ambient : Ambient f.callbacks [] [] := run.private_root_no_callbacks roots ▸ Ambient.none
  simpa using forest_walk f ambient []

theorem Consumes.unique {gs ks w} (a : Consumes gs w) (b : Consumes ks w) : gs = ks :=
  congrArg Cursor.unopened (a.before_unique b)

end LEE.V041.FlatSplit
