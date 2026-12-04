import TaggedMachine
import FlatWorkStack

/-! Executable tagged WholeMode on the common LIFO driver (34782113,
execution_state.rs:648–725). With the observer disabled the only constructible
continuation is the tag's EndPublicSubtree. An observer can insert a marker
to record the otherwise silent end of a private subtree. The two runs agree
on all actual handler inputs, guest stores and prediction-group contents. -/
set_option autoImplicit false
namespace LEE.V041.Tagged
open WorkStack

inductive WholeCont (observe : Bool) where
  | endPublic
  | sample (token : Token) (enabled : observe = true)

structure WholeLocal where
  publicSide : Side
  book : FlatWorkStack.Book
  word : List Token

structure WholeResult where
  privateSide : Side
  publicSide : Side
  book : FlatWorkStack.Book
  word : List Token

abbrev WholeCfg (observe : Bool) := Config (WholeCont observe) WholeLocal
abbrev WholeMove (observe : Bool) := Move (WholeCont observe) WholeLocal WholeResult

private def record (observe : Bool) (w : List Token) := if observe then w else []

private theorem record_append (o : Bool) (x y : List Token) :
    record o (x++y) = record o x ++ record o y := by cases o <;> simp [record]

private def markers (o : Bool) : Token → List (Item (WholeCont o))
  | .endPublic => [.resume .endPublic]
  | k => if on : o = true then [.resume (.sample k on)] else []

private def token {o : Bool} : WholeCont o → Token
  | .endPublic => .endPublic
  | .sample k _ => k

private def encodeItem (o : Bool) : FlatWorkStack.Item → List (Item (WholeCont o))
  | .deliver j => [.deliver j]
  | .resume k => markers o k

private def wholeDispatch (h : Handler) (j : Job) (s t : Side) :
    Except Error (Side × Side × List Job) :=
  match j with
  | .priv d => match dispatch h .hidden d s with
    | some (u,sent) => .ok (u,t,sent)
    | none => .error (.handler (.hidden d.receiver))
  | .pub d => match dispatch h .visible d t with
    | some (v,sent) => .ok (s,v,sent)
    | none => .error (.handler (.visible d.receiver))

private theorem dispatch_iff {h j s t u v sent} : wholeDispatch h j s t = .ok (u,v,sent) ↔
    FlatWorkStack.Fired h j s t sent u v := by
  constructor
  · intro hit
    cases j with
    | priv d =>
      cases answer : dispatch h .hidden d s with
      | none => simp [wholeDispatch,answer] at hit
      | some pair => obtain ⟨y,js⟩ := pair; cases (by simpa [wholeDispatch,answer] using hit : (y,t,js)=(u,v,sent)); exact .priv answer
    | pub d =>
      cases answer : dispatch h .visible d t with
      | none => simp [wholeDispatch,answer] at hit
      | some pair => obtain ⟨y,js⟩ := pair; cases (by simpa [wholeDispatch,answer] using hit : (s,y,js)=(u,v,sent)); exact .pub answer
  · intro fired; cases fired <;> simp_all [wholeDispatch]

def wholeDeliver (o : Bool) (h : Handler) (j : Job) (q : WholeCfg o) : WholeMove o :=
  match wholeDispatch h j q.state q.mode.publicSide with
  | .error e => .inl (.error e)
  | .ok (u,v,sent) =>
    .inr ⟨pushBatch Item.deliver sent ((FlatWorkStack.stops j).flatMap (markers o) ++ q.stack),u,
          ⟨v,q.mode.book.read (FlatWorkStack.starts j),q.mode.word ++ record o (FlatWorkStack.starts j)⟩⟩

def wholeResume (o : Bool) (c : WholeCont o) (q : WholeCfg o) : WholeMove o :=
  .inr {q with mode := {q.mode with book := q.mode.book.note (token c), word := q.mode.word ++ record o [token c]}}

def wholeStep (o : Bool) (h : Handler) : WholeCfg o → WholeMove o :=
  step (wholeDeliver o h) (wholeResume o) (fun s m => .ok ⟨s,m.publicSide,m.book,m.word⟩)

def wholeStart (o : Bool) (r m : Nat) (s t : Side) : WholeCfg o :=
  ⟨[.deliver (.priv ⟨none,r,m⟩)],s,⟨t,FlatWorkStack.Book.empty,[]⟩⟩

def wholeRun (h : Handler) (r m : Nat) (s t : Side) : Part (Except Error WholeResult) :=
  eval (wholeStep true h) (wholeStart true r m s t)

def wholePreview (h : Handler) (r m : Nat) (s t : Side) : Part (Except Error WholeResult) :=
  eval (wholeStep false h) (wholeStart false r m s t)

private def state (o : Bool) (stack : List FlatWorkStack.Item) (s t : Side) (b : FlatWorkStack.Book)
    (prior : List Token) : WholeCfg o :=
  ⟨stack.flatMap (encodeItem o),s,⟨t,b,prior⟩⟩

private def well : FlatWorkStack.Item → Prop
  | .deliver _ => True
  | .resume k => k = .endPublic ∨ k = .endPrivate

private theorem rest_well {j rest sent} (ok : ∀ x ∈ rest, well x) :
    ∀ x ∈ FlatWorkStack.deliveries sent ++ FlatWorkStack.resumes j ++ rest, well x := by
  intro x hx
  simp only [List.mem_append,FlatWorkStack.deliveries,FlatWorkStack.resumes,List.mem_map] at hx
  rcases hx with ((⟨y,_,rfl⟩ | ⟨k,hk,rfl⟩) | hx)
  · trivial
  · unfold FlatWorkStack.stops at hk
    cases e : FlatWorkStack.crossing j with
    | none => simp [e] at hk
    | some c => cases c <;> simp [e,FlatWorkStack.Crossing.stop] at hk <;> subst k <;> simp [well]
  · exact ok x hx

private theorem stack_map (o : Bool) (sent : List Job) (j : Job) (rest : List FlatWorkStack.Item) :
    (FlatWorkStack.deliveries sent ++ FlatWorkStack.resumes j ++ rest).flatMap (encodeItem o) =
      sent.map Item.deliver ++ ((FlatWorkStack.stops j).flatMap (markers o) ++ rest.flatMap (encodeItem o)) := by
  simp [FlatWorkStack.deliveries,FlatWorkStack.resumes,List.flatMap_map,Function.comp_def,encodeItem]
  induction sent with
  | nil => rfl
  | cons j js ih => simpa using congrArg (List.cons (Item.deliver j)) ih

private theorem toWhole {h stack s t b w u v final} (run : FlatWorkStack.Run h stack s t b w u v final)
    (ok : ∀ x ∈ stack, well x) (o : Bool) (prior : List Token) :
    Graph (wholeStep o h) (state o stack s t b prior) (.ok ⟨u,v,final,prior ++ record o w⟩) := by
  induction run generalizing prior with
  | done => apply Graph.stop; simp [state,wholeStep,step,record]
  | @resume k rest s t b w u v final _ ih =>
    have tail := ih (fun i hi => ok _ (by simp [hi])) (prior++record o [k])
    have dest : prior ++ record o (k::w) = (prior++record o [k]) ++ record o w := by
      rw [List.append_assoc,← record_append]; rfl
    rw [dest]
    rcases ok (.resume k) (by simp) with rfl | rfl
    · exact Graph.next rfl tail
    · cases o with
      | true => exact Graph.next rfl tail
      | false => simpa [state,FlatWorkStack.Book.note,encodeItem,markers,record] using tail
  | @deliver j rest s t b sent x y w u v final fired _ ih =>
    have tail := ih (rest_well (fun i hi => ok _ (by simp [hi]))) (prior++record o (FlatWorkStack.starts j))
    rw [record_append,← List.append_assoc]
    apply Graph.next _ tail
    change wholeDeliver o h j (state o rest s t b prior) = _
    simp only [state,wholeDeliver,dispatch_iff.mpr fired,pushBatch_eq,stack_map]


private theorem fromWhole {o h stack s t b u v final total} (n : Nat) (prior : List Token)
    (valid : ∀ x ∈ stack, well x)
    (ok : fuel (wholeStep o h) n (state o stack s t b prior) = some (.ok ⟨u,v,final,total⟩)) :
    ∃ w, total = prior ++ record o w ∧ FlatWorkStack.Run h stack s t b w u v final := by
  induction n generalizing stack s t b prior with
  | zero => cases ok
  | succ n ih =>
    induction stack with
    | nil =>
      change some (Except.ok (WholeResult.mk s t b prior)) = _ at ok
      cases ok; exact ⟨[],by cases o <;> simp [record],.done⟩
    | cons item rest shorter =>
      have saved : ∀ x ∈ rest, well x := fun x m => valid x (by simp [m])
      cases item with
      | resume k =>
        rcases valid (.resume k) (by simp) with rfl | rfl
        · have hit : wholeStep o h (state o (.resume .endPublic :: rest) s t b prior) =
              .inr (state o rest s t (b.note .endPublic) (prior++record o [.endPublic])) := rfl
          rw [fuel,hit] at ok
          obtain ⟨w,hw,run⟩ := ih _ saved ok
          refine ⟨.endPublic::w,?_,.resume run⟩
          cases o <;> simpa [record] using hw
        · cases o with
          | true =>
            have hit : wholeStep true h (state true (.resume .endPrivate :: rest) s t b prior) =
                .inr (state true rest s t (b.note .endPrivate) (prior++[.endPrivate])) := rfl
            rw [fuel,hit] at ok
            obtain ⟨w,hw,run⟩ := ih _ saved ok
            exact ⟨.endPrivate::w,by simpa [record] using hw,.resume run⟩
          | false =>
            -- This stack marker is a ghost. The native run spends no fuel here.
            obtain ⟨w,hw,run⟩ := shorter saved (by simpa [state,encodeItem,markers] using ok)
            exact ⟨.endPrivate::w,hw,.resume run⟩
      | deliver j =>
        cases hit : wholeDispatch h j s t with
        | error e =>
          have bad : wholeStep o h (state o (.deliver j :: rest) s t b prior) = .inl (.error e) := by
            change wholeDeliver o h j _ = _
            simp [wholeDeliver,state,hit]
          simp [fuel,bad] at ok
        | ok pair =>
          obtain ⟨x,y,sent⟩ := pair
          have hitStep : wholeStep o h (state o (.deliver j :: rest) s t b prior) =
              .inr (state o (FlatWorkStack.deliveries sent ++ FlatWorkStack.resumes j ++ rest)
                x y (b.read (FlatWorkStack.starts j)) (prior ++ record o (FlatWorkStack.starts j))) := by
            change wholeDeliver o h j (state o rest s t b prior) = _
            simp only [state,wholeDeliver,hit,pushBatch_eq,stack_map]
          rw [fuel,hitStep] at ok
          obtain ⟨w,hw,run⟩ := ih _ (rest_well saved) ok
          exact ⟨_,by simpa [record_append,List.append_assoc] using hw,.deliver (dispatch_iff.mp hit) run⟩

theorem whole_success_iff {h r m s t gs w u v} :
    .ok ⟨u,v,⟨gs,[],[]⟩,w⟩ ∈ wholeRun h r m s t ↔ FlatWorkStack.Accepted h r m s t gs w u v := by
  let jobs := [FlatWorkStack.Item.deliver (.priv ⟨none,r,m⟩)]
  constructor
  · intro accepted
    obtain ⟨n,ok⟩ := graph_iff_fuel.mp (mem_eval_iff.mp accepted)
    obtain ⟨_,eq,run⟩ := fromWhole (stack := jobs) (s := s) (t := t) (b := FlatWorkStack.Book.empty) n [] (by simp [jobs,well]) ok
    simpa [eq,record] using run
  · intro run
    exact mem_eval_iff.mpr (toWhole run (by simp [well]) true [])

/-- Erasing the observer removes all private-close samples. The original
EndPublicSubtree driver returns the same predictions, stores and input logs. -/
theorem whole_erases {h r m s t gs w u v}
    (instrumented : .ok ⟨u,v,⟨gs,[],[]⟩,w⟩ ∈ wholeRun h r m s t) :
    .ok ⟨u,v,⟨gs,[],[]⟩,[]⟩ ∈ wholePreview h r m s t :=
  mem_eval_iff.mpr (toWhole (whole_success_iff.mp instrumented) (by simp [well]) false [])


/-- Every successful preview has a complete observed execution with the
same stores, handler inputs and prediction book. Observational closes are
reconstructed by induction even when the preview consumes no fuel for them. -/
theorem preview_iff_observed {h r m s t u v book} :
    .ok ⟨u,v,book,[]⟩ ∈ wholePreview h r m s t ↔
      ∃ w, .ok ⟨u,v,book,w⟩ ∈ wholeRun h r m s t := by
  let jobs := [FlatWorkStack.Item.deliver (.priv ⟨none,r,m⟩)]
  have valid : ∀ x ∈ jobs, well x := by simp [jobs,well]
  constructor
  · intro accepted
    obtain ⟨n,ok⟩ := graph_iff_fuel.mp (mem_eval_iff.mp accepted)
    obtain ⟨w,_,run⟩ := fromWhole (o := false) (stack := jobs) (s := s) (t := t)
      (b := FlatWorkStack.Book.empty) n [] valid ok
    exact ⟨w,mem_eval_iff.mpr (toWhole run valid true [])⟩
  · rintro ⟨_,accepted⟩
    obtain ⟨n,ok⟩ := graph_iff_fuel.mp (mem_eval_iff.mp accepted)
    obtain ⟨_,_,run⟩ := fromWhole (o := true) (stack := jobs) (s := s) (t := t)
      (b := FlatWorkStack.Book.empty) n [] valid ok
    exact mem_eval_iff.mpr (toWhole run valid false [])

/-- A successful private-root actual preview has neither an outstanding
public segment nor an unscoped callback. The list of created rows is its
entire protocol output. -/
theorem preview_closed {h r m s t u v book word}
    (preview : .ok ⟨u,v,book,word⟩ ∈ wholePreview h r m s t) :
    book = ⟨book.rows,[],[]⟩ ∧ word = [] := by
  let js := [Job.priv ⟨none,r,m⟩]
  obtain ⟨n,ok⟩ := graph_iff_fuel.mp (mem_eval_iff.mp preview)
  obtain ⟨w,wordEq,run⟩ := fromWhole (o := false) (stack := FlatWorkStack.deliveries js)
    (s := s) (t := t) (b := FlatWorkStack.Book.empty) n [] (by simp [js,FlatWorkStack.deliveries,well]) ok
  obtain ⟨forest,roots,exec,rfl⟩ := run.forest
  have eq := run.book
  rw [forest.read_word _ (by simp [FlatWorkStack.Book.empty,FlatWorkStack.Book.valid]),
    exec.private_root_no_callbacks roots] at eq
  exact ⟨by rw [eq]; rfl,wordEq⟩

end LEE.V041.Tagged
