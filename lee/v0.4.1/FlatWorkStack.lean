import WorkStackCore

/-! # Finite synchronous execution with nested crossings at v0.4.1

The tagged whole interpreter has one LIFO agenda, a vector of prediction groups,
and a stack of open group indices (execution_state.rs:648–719, 1202–1239, 1429–1531,
commit 347821138182b9daf09b5a8472ef003d959f51b2). This module compares that machine
to an independent execution forest. End-private markers instrument the traversal:
they record the extent of the private callback and do not affect whole-mode groups
or guest state. Canonical synchronous calls, handler observations, and staged actor
states have the same interpretation as in WorkStack. Private callbacks may reenter
public execution to arbitrary finite depth.
-/
set_option autoImplicit false
namespace LEE.V041.FlatWorkStack
open WorkStack

inductive Crossing where
  | outward (d : Call)
  | inward (d : Call)
  deriving DecidableEq, Repr

def crossing : Job → Option Crossing
  | .pub (d@⟨some (.hidden _), _, _⟩) => some (.outward d)
  | .priv (d@⟨some (.visible _), _, _⟩) => some (.inward d)
  | _ => none

def Crossing.start : Crossing → Token
  | .outward d => .toPublic d
  | .inward d => .toPrivate d

def Crossing.stop : Crossing → Token
  | .outward _ => .endPublic
  | .inward _ => .endPrivate

def opening (j : Job) := (crossing j).map Crossing.start
def starts (j : Job) := (opening j).toList
def stops (j : Job) := ((crossing j).map Crossing.stop).toList

inductive Forest where
  | nil
  | cons (job : Job) (children rest : Forest)
  deriving Repr

def Forest.roots : Forest → List Job
  | .nil => []
  | .cons j _ rest => j :: rest.roots

def Forest.word : Forest → List Token
  | .nil => []
  | .cons j children rest => starts j ++ children.word ++ stops j ++ rest.word

/-- Callbacks belonging to the ambient open group, and groups opened in this forest,
in creation order. A nested outward call takes its own descendants' callbacks. -/
def Forest.summary : Forest → List Call × List (List Call)
  | .nil => ([], [])
  | .cons j children rest =>
    let (inside, nested) := children.summary
    let (later, groups) := rest.summary
    match crossing j with
    | some (.outward _) => (later, inside :: (nested ++ groups))
    | some (.inward d) => (d :: (inside ++ later), nested ++ groups)
    | none => (inside ++ later, nested ++ groups)

def Forest.callbacks (f : Forest) := f.summary.1
def Forest.groups (f : Forest) := f.summary.2

/-- Big-step semantics: the *actual* response list is precisely the roots of the
child forest. Every child's descendants finish before its next sibling starts. -/
inductive Exec (h : Handler) : Forest → Side → Side → Side → Side → Prop where
  | nil {s t} : Exec h .nil s t s t
  | priv {d children rest s t next u v s' t'} :
      dispatch h .hidden d s = some (next, children.roots) →
      Exec h children next t u v → Exec h rest u v s' t' →
      Exec h (.cons (.priv d) children rest) s t s' t'
  | pub {d children rest s t next u v s' t'} :
      dispatch h .visible d t = some (next, children.roots) →
      Exec h children s next u v → Exec h rest u v s' t' →
      Exec h (.cons (.pub d) children rest) s t s' t'

structure Book where
  rows : List (List Call)
  active : List Nat
  /-- Records an invalid callback when reasoning about arbitrary stack prefixes.
  Accepted transactions require this list empty. -/
  orphan : List Call := []
  deriving DecidableEq, Repr

def Book.empty : Book := ⟨[], [], []⟩

def Book.note (b : Book) : Token → Book
  | .toPublic _ => { b with rows := b.rows ++ [[]], active := b.rows.length :: b.active }
  | .toPrivate d => match b.active with
    | [] => { b with orphan := b.orphan ++ [d] }
    | i :: _ => { b with rows := b.rows.modify i (· ++ [d]) }
  | .endPublic => { b with active := b.active.tail }
  | .endPrivate => b

def Book.read (b : Book) (w : List Token) := w.foldl Book.note b

inductive Item where
  | deliver (j : Job)
  | resume (token : Token)
  deriving DecidableEq, Repr

def deliveries (jobs : List Job) := jobs.map Item.deliver
def resumes (j : Job) := (stops j).map Item.resume

/-- Either side's guest invocation changes just that side. -/
inductive Fired (h : Handler) : Job → Side → Side → List Job → Side → Side → Prop where
  | priv {d s t sent next} : dispatch h .hidden d s = some (next, sent) →
      Fired h (.priv d) s t sent next t
  | pub {d s t sent next} : dispatch h .visible d t = some (next, sent) →
      Fired h (.pub d) s t sent s next

/-- Flat whole run. The front is popped; new deliveries precede the subtree close
and the saved suffix. A real group is allocated at entry and mutated on callbacks,
before running the children. Its index is popped on its own public close. -/
inductive Run (h : Handler) :
    List Item → Side → Side → Book → List Token → Side → Side → Book → Prop where
  | done {s t b} : Run h [] s t b [] s t b
  | resume {k rest s t b w s' t' out} :
      Run h rest s t (b.note k) w s' t' out →
      Run h (.resume k :: rest) s t b (k :: w) s' t' out
  | deliver {j rest s t b sent u v w s' t' out} :
      Fired h j s t sent u v →
      Run h (deliveries sent ++ resumes j ++ rest) u v (b.read (starts j)) w s' t' out →
      Run h (.deliver j :: rest) s t b (starts j ++ w) s' t' out

@[simp] theorem Book.read_append (b : Book) (x y : List Token) :
    b.read (x ++ y) = (b.read x).read y := by simp [Book.read]

def Book.valid (b : Book) : Prop := ∀ i ∈ b.active, i < b.rows.length

/-- Effect of a forest on existing rows: extend its ambient group, then append
one completed row per new group. This is a summary operation, unused by Run. -/
def Book.extend (b : Book) (calls : List Call) (groups : List (List Call)) : Book :=
  match b.active with
  | [] => { b with rows := b.rows ++ groups, orphan := b.orphan ++ calls }
  | i :: _ => { b with rows := b.rows.modify i (· ++ calls) ++ groups }

private theorem modify_prefix {α : Type} (f : α → α) {xs : List α} {i : Nat}
    (lt : i < xs.length) (ys : List α) :
    (xs ++ ys).modify i f = xs.modify i f ++ ys := by
  induction xs generalizing i with
  | nil => simp at lt
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih (by simpa using lt)]

private theorem modify_new {α : Type} (f : α → α) (xs : List α) (x : α) :
    (xs ++ [x]).modify xs.length f = xs ++ [f x] := by
  induction xs <;> simp_all

@[simp] private theorem extend_empty (b : Book) : b.extend [] [] = b := by
  cases b with
  | mk rows active orphan =>
    cases active <;> simp [Book.extend]
    exact List.modify_id _ _

private theorem extend_valid {b : Book} (valid : b.valid) (c g) : (b.extend c g).valid := by
  cases b with
  | mk rows active orphan =>
    cases active with
    | nil => simp [Book.extend, Book.valid]
    | cons i more =>
      intro j mem
      have old := valid j mem
      simp [Book.extend] at *
      omega

private theorem extend_twice {b : Book} (valid : b.valid) (c d g q) :
    (b.extend c g).extend d q = b.extend (c ++ d) (g ++ q) := by
  cases b with
  | mk rows active orphan =>
    cases active with
    | nil => simp [Book.extend, List.append_assoc]
    | cons i more =>
      have hi : i < rows.length := valid i (by simp)
      have hm : i < (rows.modify i (· ++ c)).length := by simpa using hi
      simp [Book.extend, modify_prefix _ hm, List.modify_modify_eq, Function.comp_def,
        List.append_assoc]

private theorem open_valid {b : Book} (valid : b.valid) (d) : (b.note (.toPublic d)).valid := by
  intro i mem
  simp [Book.note] at mem ⊢
  rcases mem with rfl | mem
  · omega
  · exact Nat.lt_succ_of_lt (valid _ mem)

private theorem close_open (b : Book) (d c g) :
    (((b.note (.toPublic d)).extend c g).note .endPublic) = b.extend [] (c :: g) := by
  cases b with
  | mk rows active orphan =>
    cases active <;> simp [Book.note, Book.extend, modify_new, List.append_assoc]
    exact (List.modify_id _ _).symm

private theorem note_callback (b : Book) (d) : b.note (.toPrivate d) = b.extend [d] [] := by
  cases b with
  | mk rows active orphan => cases active <;> simp [Book.note, Book.extend]

/-- Independent grouping theorem: a mutable update at the innermost still-open
allocation agrees with the recursive subtree summary, including after a younger
group has closed. This theorem quantifies over every finite forest. -/
theorem Forest.read_word (f : Forest) (b : Book) (valid : b.valid) :
    b.read f.word = b.extend f.callbacks f.groups := by
  induction f generalizing b with
  | nil => simp [Forest.word, Forest.callbacks, Forest.groups, Forest.summary, Book.read]
  | cons j children rest childIH restIH =>
    cases cut : crossing j with
    | none =>
      simp only [Forest.word, starts, opening, stops, cut, Option.map_none, Option.toList_none,
        List.nil_append, List.append_nil, Book.read_append]
      change (b.read children.word).read rest.word = _
      rw [childIH _ valid, restIH _ (extend_valid valid _ _), extend_twice valid]
      simp [Forest.callbacks, Forest.groups, Forest.summary, cut]
    | some dir =>
      cases dir with
      | outward d =>
        simp only [Forest.word, starts, opening, stops, cut, Option.map_some, Option.toList_some,
          Crossing.start, Crossing.stop, Book.read_append]
        change (((b.note (.toPublic d)).read children.word).note .endPublic).read rest.word = _
        rw [childIH _ (open_valid valid _), close_open, restIH _ (extend_valid valid _ _),
          extend_twice valid]
        simp [Forest.callbacks, Forest.groups, Forest.summary, cut]
      | inward d =>
        simp only [Forest.word, starts, opening, stops, cut, Option.map_some, Option.toList_some,
          Crossing.start, Crossing.stop, Book.read_append]
        change ((b.note (.toPrivate d)).read children.word).read rest.word = _
        rw [note_callback, childIH _ (extend_valid valid _ _), extend_twice valid,
          restIH _ (extend_valid valid _ _), extend_twice valid]
        simp [Forest.callbacks, Forest.groups, Forest.summary, cut]

def PrivateOrigin : Job → Prop
  | .pub d => ∃ n, d.sender = some (.hidden n)
  | .priv d => d.sender = none ∨ ∃ n, d.sender = some (.hidden n)

private theorem private_outputs {h d s n sent} (step : dispatch h .hidden d s = some (n, sent)) :
    ∀ j ∈ sent, PrivateOrigin j := by
  cases eq : h (.hidden d.receiver) d (s.state d.receiver) with
  | none => simp [dispatch, eq] at step
  | some response =>
    simp [dispatch, eq] at step
    obtain ⟨_, rfl⟩ := step
    intro j mem
    obtain ⟨⟨to, msg⟩, _, rfl⟩ := List.mem_map.mp mem
    cases to with
    | hidden => exact Or.inr ⟨_, rfl⟩
    | visible => exact ⟨_, rfl⟩

theorem Exec.private_origin_no_callbacks {h f s t s' t'} (run : Exec h f s t s' t')
    (source : ∀ j ∈ f.roots, PrivateOrigin j) : f.callbacks = [] := by
  induction run with
  | @nil => rfl
  | @priv d children rest s t next u v s' t' step _ _ childIH restIH =>
    have tail := restIH (fun j mem => source j (by simp [Forest.roots, mem]))
    have inside := childIH (private_outputs step)
    have head := source (.priv d) (by simp [Forest.roots])
    have silent : crossing (.priv d) = none := by
      obtain ⟨sender, receiver, msg⟩ := d
      rcases head with eq | ⟨n, eq⟩ <;> cases eq <;> rfl
    simpa [Forest.callbacks, Forest.summary, silent, inside, tail] using
      (show children.callbacks ++ rest.callbacks = [] by simp [inside, tail])
  | @pub d children rest s t next u v s' t' step _ _ _ restIH =>
    have tail := restIH (fun j mem => source j (by simp [Forest.roots, mem]))
    obtain ⟨n, eq⟩ := source (.pub d) (by simp [Forest.roots])
    obtain ⟨sender, receiver, msg⟩ := d
    cases eq
    exact tail

theorem Exec.private_root_no_callbacks {h f s t s' t' receiver message}
    (run : Exec h f s t s' t') (root : f.roots = [.priv ⟨none, receiver, message⟩]) :
    f.callbacks = [] := by
  apply run.private_origin_no_callbacks
  intro j mem
  rw [root, List.mem_singleton] at mem
  subst j
  exact Or.inl rfl

theorem Run.book {h stack s t b w s' t' out} (run : Run h stack s t b w s' t' out) :
    out = b.read w := by
  induction run with
  | done => rfl
  | resume _ ih => exact ih
  | deliver _ _ ih => simpa using ih

private theorem push_resumes {h s t rest b w u v out} (ks : List Token)
    (tail : Run h rest s t (b.read ks) w u v out) :
    Run h (ks.map Item.resume ++ rest) s t b (ks ++ w) u v out := by
  induction ks generalizing b with
  | nil => exact tail
  | cons k ks ih => exact .resume (ih tail)

private def Prepend (h : Handler) (f : Forest) (s t u v : Side) :=
  ∀ {rest b w s' t' out}, Run h rest u v (b.read f.word) w s' t' out →
    Run h (deliveries f.roots ++ rest) s t b (f.word ++ w) s' t' out

private theorem prepend_node {h j children rest s t a b u v l r}
    (step : Fired h j s t children.roots a b)
    (childRun : Prepend h children a b u v) (restRun : Prepend h rest u v l r) :
    Prepend h (.cons j children rest) s t l r := by
  intro k start w s' t' out tail
  have later := restRun (b := (((start.read (starts j)).read children.word).read (stops j)))
    (by simpa [Forest.word] using tail)
  have endChild := push_resumes (stops j) later
  have inside := childRun endChild
  simp only [Forest.roots, deliveries, List.map_cons, List.cons_append, Forest.word,
    List.append_assoc]
  apply Run.deliver step
  simpa [Forest.word, Forest.roots, deliveries, resumes, List.append_assoc] using inside

theorem Exec.run {h f s t u v} (exec : Exec h f s t u v) (b : Book) :
    Run h (deliveries f.roots) s t b f.word u v (b.read f.word) := by
  have pre : Prepend h f s t u v := by
    induction exec with
    | nil => intro _ _ _ _ _ _ tail; exact tail
    | priv step _ _ left right => exact prepend_node (.priv step) left right
    | pub step _ _ left right => exact prepend_node (.pub step) left right
  simpa using pre (b := b) (.done : Run h [] u v (b.read f.word) [] u v (b.read f.word))

/-- A completed suffix in which each remaining delivery already has its independently
executed child forest. This intermediate judgement is used only to invert the flat run. -/
private inductive Parsed (h : Handler) : List Item → Side → Side → List Token → Side → Side → Prop where
  | nil {s t} : Parsed h [] s t [] s t
  | resume {k rest s t w s' t'} :
      Parsed h rest s t w s' t' → Parsed h (.resume k :: rest) s t (k :: w) s' t'
  | node {j children rest s t a b u v w s' t'} :
      Fired h j s t children.roots a b → Exec h children a b u v →
      Parsed h rest u v w s' t' →
      Parsed h (.deliver j :: rest) s t (starts j ++ children.word ++ stops j ++ w) s' t'

private theorem exec_node {h j children rest s t a b u v s' t'}
    (step : Fired h j s t children.roots a b)
    (left : Exec h children a b u v) (right : Exec h rest u v s' t') :
    Exec h (.cons j children rest) s t s' t' := by
  cases step with
  | priv eq => exact .priv eq left right
  | pub eq => exact .pub eq left right

private theorem take_deliveries {h k s t w s' t'} (jobs : List Job)
    (run : Parsed h (deliveries jobs ++ k) s t w s' t') :
    ∃ f u v q, f.roots = jobs ∧ Exec h f s t u v ∧ w = f.word ++ q ∧ Parsed h k u v q s' t' := by
  induction jobs generalizing s t w with
  | nil => exact ⟨.nil, _, _, _, rfl, .nil, rfl, run⟩
  | cons j jobs ih =>
    cases run with
    | node fired children rest =>
      obtain ⟨f, u, v, q, shape, frun, rfl, cont⟩ := ih rest
      exact ⟨.cons j _ f, u, v, q, by simp [Forest.roots, shape],
        exec_node fired children frun, by simp [Forest.word, List.append_assoc], cont⟩

private theorem take_resumes {h k s t w s' t'} (ks : List Token)
    (run : Parsed h (ks.map Item.resume ++ k) s t w s' t') :
    ∃ q, w = ks ++ q ∧ Parsed h k s t q s' t' := by
  induction ks generalizing w with
  | nil => exact ⟨_, rfl, run⟩
  | cons a ks ih =>
    cases run with
    | resume tail =>
      obtain ⟨q, rfl, cont⟩ := ih tail
      exact ⟨q, rfl, cont⟩

private theorem Run.parse {h stack s t b w s' t' out} (run : Run h stack s t b w s' t' out) :
    Parsed h stack s t w s' t' := by
  induction run with
  | done => exact .nil
  | resume _ ih => exact .resume ih
  | @deliver j rest s t b sent u v w s' t' out step _ ih =>
    obtain ⟨children, _, _, _, shape, inner, rfl, closing⟩ :=
      take_deliveries sent (by simpa [List.append_assoc] using ih)
    obtain ⟨q, rfl, cont⟩ := take_resumes (stops j) closing
    rw [← shape] at step
    simpa [List.append_assoc] using Parsed.node step inner cont

theorem Run.forest {h jobs s t b w s' t' out}
    (run : Run h (deliveries jobs) s t b w s' t' out) :
    ∃ f, f.roots = jobs ∧ Exec h f s t s' t' ∧ f.word = w := by
  obtain ⟨f, _, _, _, roots, exec, eq, cont⟩ :=
    take_deliveries (k := []) jobs (by simpa using run.parse)
  cases cont
  exact ⟨f, roots, exec, by simpa using eq.symm⟩

def Accepted (h : Handler) (receiver message : Nat) (s t : Side)
    (groups : List (List Call)) (w : List Token) (s' t' : Side) :=
  Run h [.deliver (.priv ⟨none, receiver, message⟩)] s t Book.empty w s' t' ⟨groups, [], []⟩

/-- The independently evaluated forest recovers every real group's exact contents
and position, the complete four-token protocol word, and both ordered input logs
and terminal stores. Conversely, such a forest schedules a finite flat run. -/
theorem private_root_flat_iff_forest {h receiver message s t groups w s' t'} :
    Accepted h receiver message s t groups w s' t' ↔
      ∃ f, f.roots = [.priv ⟨none, receiver, message⟩] ∧ Exec h f s t s' t' ∧
        f.groups = groups ∧ f.word = w := by
  have valid : Book.empty.valid := by simp [Book.empty, Book.valid]
  constructor
  · intro run
    obtain ⟨f, roots, exec, rfl⟩ :=
      Run.forest (jobs := [.priv ⟨none, receiver, message⟩]) run
    have eq := Run.book run
    rw [f.read_word _ valid] at eq
    exact ⟨f, roots, exec, (congrArg Book.rows eq).symm, rfl⟩
  · rintro ⟨f, roots, exec, rfl, rfl⟩
    have run := exec.run Book.empty
    rw [roots, f.read_word _ valid, exec.private_root_no_callbacks roots] at run
    exact run

private theorem Fired.unique {h j s t x a b y u v} (first : Fired h j s t x a b)
    (other : Fired h j s t y u v) : x = y ∧ a = u ∧ b = v := by
  cases first with
  | priv eq =>
    cases other with
    | priv eq' => rw [eq] at eq'; cases eq'; exact ⟨rfl, rfl, rfl⟩
  | pub eq =>
    cases other with
    | pub eq' => rw [eq] at eq'; cases eq'; exact ⟨rfl, rfl, rfl⟩

theorem Run.unique {h stack s t b w a c out} (first : Run h stack s t b w a c out)
    {q u v otherBook} (other : Run h stack s t b q u v otherBook) :
    w = q ∧ a = u ∧ c = v ∧ out = otherBook := by
  induction first generalizing q u v otherBook with
  | done => cases other; exact ⟨rfl, rfl, rfl, rfl⟩
  | resume _ ih =>
    cases other with
    | resume more =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih more
      exact ⟨rfl, rfl, rfl, rfl⟩
  | deliver fired _ ih =>
    cases other with
    | deliver live more =>
      obtain ⟨rfl, rfl, rfl⟩ := fired.unique live
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih more
      exact ⟨rfl, rfl, rfl, rfl⟩

namespace Checks

private def initial : Side := ⟨fun _ => 0, []⟩
private def outer : Call := ⟨some (.hidden 0), 0, 1⟩
private def first : Call := ⟨some (.visible 0), 1, 2⟩
private def inner : Call := ⟨some (.hidden 1), 0, 3⟩
private def second : Call := ⟨some (.visible 0), 1, 4⟩

private def actors : Handler := fun a d pre =>
  match a, d.message, pre with
  | .hidden 0, 0, 0 => some ⟨1, [(.visible 0, 1)]⟩
  | .visible 0, 1, 0 => some ⟨1, [(.hidden 1, 2), (.hidden 1, 4)]⟩
  | .hidden 1, 2, 0 => some ⟨1, [(.visible 0, 3)]⟩
  | .visible 0, 3, 1 => some ⟨2, []⟩
  | .hidden 1, 4, 1 => some ⟨2, []⟩
  | _, _, _ => none

private def word : List Token :=
  [.toPublic outer, .toPrivate first, .toPublic inner, .endPublic,
   .endPrivate, .toPrivate second, .endPrivate, .endPublic]

/-- Direct derivation using only the flat stack. The outer public handler sends two
callbacks. The first opens and closes a quiet public group. When its later sibling is
popped, group zero is active again even though group one is the newest allocation. -/
theorem restored_outer_group :
    ∃ s t, Accepted actors 0 0 initial initial [[first, second], []] word s t ∧
      s.inputs = [(⟨none, 0, 0⟩, 0), (first, 0), (second, 1)] ∧
      t.inputs = [(outer, 0), (inner, 1)] ∧ s.state 1 = 2 ∧ t.state 0 = 2 := by
  exact ⟨_, _,
    Run.deliver (.priv rfl) (Run.deliver (.pub rfl) (Run.deliver (.priv rfl)
      (Run.deliver (.pub rfl) (.resume (.resume (Run.deliver (.priv rfl)
        (.resume (.resume .done)))))))),
    rfl, rfl, rfl, rfl⟩

theorem newest_group_mismatch (w : List Token) (s t : Side) :
    ¬ Accepted actors 0 0 initial initial [[first], [second]] w s t := by
  intro bad
  obtain ⟨_, _, good, _⟩ := restored_outer_group
  have rows := congrArg Book.rows (Run.unique good bad).2.2.2
  contradiction

theorem missing_nested_close (gs : List (List Call)) (s t : Side) :
    ¬ Accepted actors 0 0 initial initial gs
      [.toPublic outer, .toPrivate first, .toPublic inner,
       .endPrivate, .toPrivate second, .endPrivate, .endPublic] s t := by
  intro bad
  obtain ⟨_, _, good, _⟩ := restored_outer_group
  have tokens := (Run.unique good bad).1
  contradiction

end Checks

end LEE.V041.FlatWorkStack
