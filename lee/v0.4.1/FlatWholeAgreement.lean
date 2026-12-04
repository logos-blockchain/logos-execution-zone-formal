import FlatRefinementCore

/-! The tagged agenda fires a delivery when it opens a boundary. The whole component
agenda first emits the boundary, then fires that delivery at its destination. Every
other delivery or closing marker advances both agendas once. -/
set_option autoImplicit false
namespace LEE.V041.FlatRefinement
namespace FlatWhole
open WorkStack (Actor Call Job Side Token Handler)
open FlatWorkStack (Item Fired Book)
open Component
private abbrev Cells := Actor → Nat
private abbrev Q := Whole.State Actor Nat (fun _ => Nat)
private abbrev Trace := Whole.Trace Actor Nat Nat
private abbrev step (h : Handler) := Whole.step side (program h)
private def action : Item → Whole.Action Actor Nat
  | .deliver j => .issue (toDelivery j)
  | .resume _ => .returnToCaller
private def state (b : Bool) (items : List Item) (s t : Side) : Q :=
  ⟨b,items.map action,Refinement.cells s t⟩
private def home (j : Job) := side (toDelivery j).target
private def issuer (j : Job) := ((toDelivery j).sender.map side).getD (home j)
private def close (b : Bool) := if b then Token.endPublic else .endPrivate
private def Valid : Bool → List Item → Prop
  | _, [] => True
  | b,.deliver j :: rest => issuer j = b ∧ Valid b rest
  | b,.resume k :: rest => k = close b ∧ Valid (!b) rest

private def event (j : Job) (s t : Side) : Event :=
  (toDelivery j,Refinement.cells s t (toDelivery j).target)
private def fire (h : Handler) (s t : Side) : Job → Option (Side × Side × List Job)
  | .priv d => (WorkStack.dispatch h .hidden d s).map fun (u,js) => (u,t,js)
  | .pub d => (WorkStack.dispatch h .visible d t).map fun (v,js) => (s,v,js)

private theorem fired_iff {h s t j u v js} :
    fire h s t j = some (u,v,js) ↔ Fired h j s t js u v := by
  constructor
  · intro eq
    cases j <;> simp only [fire,Option.map_eq_some_iff] at eq
    · obtain ⟨⟨_,_⟩,hit,eq⟩ := eq; cases eq; exact .priv hit
    · obtain ⟨⟨_,_⟩,hit,eq⟩ := eq; cases eq; exact .pub hit
  · intro run
    cases run with
    | priv hit => simp [fire,hit]
    | pub hit => simp [fire,hit]

private def appendTrace (x y : Trace) : Trace := ⟨x.wire ++ y.wire,x.events ++ y.events⟩

/-- Optional first step when a tagged public/private crossing changes owner. -/
private inductive Enter (h : Handler) : Q → List (Bool × Port (Delivery Actor Nat)) → Q → Prop where
  | same {q} : Enter h q [] q
  | cross {q wire u} : step h q = .more ⟨wire,[]⟩ u → Enter h q wire u

private theorem enter (h : Handler) (b : Bool) (j : Job) (rest : List Item) (s t : Side) (ok : issuer j = b) :
    Enter h (state b (.deliver j :: rest) s t) (ports (FlatWorkStack.starts j))
      (state (home j) (.deliver j :: FlatWorkStack.resumes j ++ rest) s t) := by
  subst b
  cases j with
  | priv d | pub d =>
    obtain ⟨sender,id,msg⟩ := d
    cases sender with
    | none => exact .same
    | some a => cases a <;> first | exact .same | exact .cross rfl

private theorem resumed (h : Handler) (b : Bool) (rest : List Item) (s t : Side) :
    step h (state b (.resume (close b) :: rest) s t) =
      .more ⟨[encode (close b)],[]⟩ (state (!b) rest s t) := by cases b <;> rfl

private theorem after_enter (j : Job) (b : Bool) (rest : List Item)
    (issued : issuer j = b) (valid : Valid b rest) :
    Valid (home j) (FlatWorkStack.resumes j ++ rest) := by
  subst b
  cases j with
  | priv d | pub d =>
    obtain ⟨sender,n,m⟩ := d
    cases sender with
    | none => exact valid
    | some a => cases a <;> first | exact valid | exact ⟨rfl,valid⟩

private theorem children (sender : Actor) (xs : List (Actor × Nat)) :
    Whole.children sender (xs.map fun (x,m) => (⟨x,m⟩ : Request Actor Nat)) =
      (FlatWorkStack.deliveries (xs.map (WorkStack.enqueue sender))).map action := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,m⟩ := x
    cases a <;> exact congrArg (_ :: ·) ih

private theorem children_valid (sender : Actor) (xs : List (Actor × Nat)) (rest : List Item)
    (ok : Valid (side sender) rest) :
    Valid (side sender) (FlatWorkStack.deliveries (xs.map (WorkStack.enqueue sender)) ++ rest) := by
  induction xs with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨a,m⟩ := x
    cases a <;> exact ⟨rfl,ih⟩

private theorem updated_private (s t : Side) (n v : Nat) (log) :
    Function.update (Refinement.cells s t) (.hidden n) v =
      Refinement.cells ⟨fun a => if a=n then v else s.state a,log⟩ t := by
  funext a; cases a <;> simp [Function.update,Refinement.cells]
private theorem updated_public (s t : Side) (n v : Nat) (log) :
    Function.update (Refinement.cells s t) (.visible n) v =
      Refinement.cells s ⟨fun a => if a=n then v else t.state a,log⟩ := by
  funext a; cases a <;> simp [Function.update,Refinement.cells]

private theorem actor_step (h : Handler) (j : Job) (rest : List Item) (s t : Side) :
    step h (state (home j) (.deliver j::rest) s t) =
      match fire h s t j with
      | none => .fail (.handler ())
      | some (u,v,js) => .more ⟨[],[event j s t]⟩ (state (home j) (FlatWorkStack.deliveries js ++ rest) u v) := by
  cases j with
  | priv d =>
    have back : toCall (toDelivery (.priv d)) = d := by cases d; rfl
    cases run : h (.hidden d.receiver) d (s.state d.receiver) with
    | none => simp [step,Whole.step,state,home,action,program,back,fire,WorkStack.dispatch,toDelivery,Refinement.cells,run,toCall,number,Refinement.number]
    | some out =>
      obtain ⟨post,sent⟩ := out
      simp [step,Whole.step,state,home,action,program,back,fire,WorkStack.dispatch,toDelivery,Refinement.cells,run,
        toCall,number,Refinement.number,event,children,List.map_append]
      exact updated_private ..
  | pub d =>
    have back : toCall (toDelivery (.pub d)) = d := by cases d; rfl
    cases run : h (.visible d.receiver) d (t.state d.receiver) with
    | none => simp [step,Whole.step,state,home,action,program,back,fire,WorkStack.dispatch,toDelivery,Refinement.cells,run,toCall,number,Refinement.number]
    | some out =>
      obtain ⟨post,sent⟩ := out
      simp [step,Whole.step,state,home,action,program,back,fire,WorkStack.dispatch,toDelivery,Refinement.cells,run,
        toCall,number,Refinement.number,event,children,List.map_append]
      exact updated_public ..

private theorem fired_facts {h s t j u v js} (run : Fired h j s t js u v) :
    u.inputs = s.inputs ++ sideLog false [event j s t] ∧
    v.inputs = t.inputs ++ sideLog true [event j s t] ∧
    ∀ rest, Valid (home j) rest → Valid (home j) (FlatWorkStack.deliveries js ++ rest) := by
  cases run with
  | @priv d s t js u hit =>
    cases eq : h (.hidden d.receiver) d (s.state d.receiver) with
    | none => simp [WorkStack.dispatch,eq] at hit
    | some r =>
      simp [WorkStack.dispatch,eq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨by cases d; rfl,by simp [sideLog,event,toDelivery,side,Refinement.publicSide],
        fun rest valid => children_valid (.hidden d.receiver) r.sends rest valid⟩
  | @pub d s t js v hit =>
    cases eq : h (.visible d.receiver) d (t.state d.receiver) with
    | none => simp [WorkStack.dispatch,eq] at hit
    | some r =>
      simp [WorkStack.dispatch,eq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨by simp [sideLog,event,toDelivery,side,Refinement.publicSide],by cases d; rfl,
        fun rest valid => children_valid (.visible d.receiver) r.sends rest valid⟩

private theorem Enter.before {h q qs wire ws es c} (entry : Enter h q wire qs)
    (tail : Machine.Run (step h) qs (.ok (⟨ws,es⟩,c))) :
    Machine.Run (step h) q (.ok (⟨wire ++ ws,es⟩,c)) := by
  cases entry with
  | same => exact tail
  | cross advance => exact Machine.Run.more advance tail

private theorem sideLog_cons (b : Bool) (e : Event) (es) :
    sideLog b (e::es) = sideLog b [e] ++ sideLog b es := by
  simpa only [List.singleton_append] using (show sideLog b ([e] ++ es) = _ by
    simp only [sideLog,List.filter_append,List.map_append])

private theorem sound {h items s t book w u v out} (run : FlatWorkStack.Run h items s t book w u v out)
    (b : Bool) (valid : Valid b items) :
    ∃ es, Machine.Run (step h) (state b items s t) (.ok (⟨ports w,es⟩,Refinement.cells u v)) ∧
      u.inputs = s.inputs ++ sideLog false es ∧ v.inputs = t.inputs ++ sideLog true es := by
  induction run generalizing b with
  | done => exact ⟨[],.done rfl,by simp [sideLog],by simp [sideLog]⟩
  | @resume k rest s t book w u v out _ ih =>
    obtain ⟨rfl,valid⟩ := valid
    obtain ⟨es,suffix,left,right⟩ := ih (!b) valid
    exact ⟨es,Machine.Run.more (resumed h b rest s t) suffix,left,right⟩
  | @deliver j rest s t book js x y w u v out fired _ ih =>
    rw [List.append_assoc] at ih
    obtain ⟨issued,valid⟩ := valid
    obtain ⟨privateLog,publicLog,spawned⟩ := fired_facts fired
    obtain ⟨es,suffix,left,right⟩ := ih (home j) (spawned _ (after_enter j b rest issued valid))
    have active := actor_step h j (FlatWorkStack.resumes j ++ rest) s t
    rw [fired_iff.mpr fired] at active
    have joined := (enter h b j rest s t issued).before (ws := ports w)
      (es := event j s t :: es) (Machine.Run.more active suffix)
    exact ⟨_,by simpa [ports,List.map_append] using joined,
      by rw [sideLog_cons false _ _,left,privateLog,List.append_assoc],
      by rw [sideLog_cons true _ _,right,publicLog,List.append_assoc]⟩

/-- A success has a finite count of individual global scheduler moves. The count
allows the reverse simulation to remove one extra crossing move before dispatch. -/
private inductive Bounded (h : Handler) : Nat → Q → Trace → Cells → Prop where
  | done {q c} : step h q = .done c → Bounded h 1 q ⟨[],[]⟩ c
  | more {n q q' pre tr c} : step h q = .more pre q' → Bounded h n q' tr c →
      Bounded h (n+1) q (appendTrace pre tr) c

private theorem bound {h q out} (r : Machine.Run (step h) q out) {tr c} (ok : out = .ok (tr,c)) :
    ∃ n, Bounded h n q tr c := by
  induction r generalizing tr c with
  | fail => cases ok
  | done eq => cases ok; exact ⟨1,.done eq⟩
  | @more q pre q' out eq _ ih =>
    cases out with
    | error => cases ok
    | ok pair =>
      obtain ⟨tail,f⟩ := pair
      cases ok
      obtain ⟨n,bounded⟩ := ih rfl
      exact ⟨_,.more eq bounded⟩

private theorem Bounded.pop {h n q tr c pre q'} (r : Bounded h n q tr c)
    (advance : step h q = .more pre q') :
    ∃ m < n, ∃ tail, tr = appendTrace pre tail ∧ Bounded h m q' tail c := by
  cases r with
  | done eq => rw [eq] at advance; contradiction
  | more eq tail =>
    rw [eq] at advance; cases advance
    exact ⟨_,Nat.lt_succ_self _,_,rfl,tail⟩

private theorem Bounded.at_done {h n q tr c final} (r : Bounded h n q tr c)
    (done : step h q = .done final) : tr = ⟨[],[]⟩ ∧ c = final := by
  cases r with
  | done eq => rw [done] at eq; cases eq; exact ⟨rfl,rfl⟩
  | more eq => rw [done] at eq; contradiction

private theorem Bounded.not_failed {h n q tr c err} (r : Bounded h n q tr c)
    (bad : step h q = .fail err) : False := by
  cases r with
  | done eq | more eq => rw [bad] at eq; contradiction

private theorem Enter.strip {h q qs ws n tr c} (entry : Enter h q ws qs) (run : Bounded h n q tr c) :
    ∃ m ≤ n, ∃ tail, tr = appendTrace ⟨ws,[]⟩ tail ∧ Bounded h m qs tail c := by
  cases entry with
  | same => exact ⟨_,le_rfl,_,rfl,run⟩
  | cross step =>
    obtain ⟨m,less,t,eq,suffix⟩ := run.pop step
    exact ⟨m,less.le,t,eq,suffix⟩

private theorem complete {h n b items s t tr c} (valid : Valid b items)
    (run : Bounded h n (state b items s t) tr c) (book : Book) :
    ∃ w u v out, FlatWorkStack.Run h items s t book w u v out ∧ tr.wire = ports w ∧
      c = Refinement.cells u v ∧ u.inputs = s.inputs ++ sideLog false tr.events ∧
        v.inputs = t.inputs ++ sideLog true tr.events := by
  induction n using Nat.strong_induction_on generalizing b items s t tr book with
  | h n ih =>
    cases items with
    | nil =>
      obtain ⟨rfl,rfl⟩ := run.at_done rfl
      exact ⟨[],s,t,book,.done,rfl,rfl,by simp [sideLog],by simp [sideLog]⟩
    | cons item rest =>
      cases item with
      | resume k =>
        obtain ⟨rfl,valid⟩ := valid
        obtain ⟨m,less,tail,rfl,suffix⟩ := run.pop (resumed h b rest s t)
        obtain ⟨w,u,v,out,flat,wire,cells,left,right⟩ := ih m less valid suffix (book.note (close b))
        exact ⟨close b::w,u,v,out,.resume flat,by simp [appendTrace,ports] at wire ⊢; exact wire,
          cells,left,right⟩
      | deliver j =>
        obtain ⟨issued,restValid⟩ := valid
        obtain ⟨m,bound,act,rfl,active⟩ := (enter h b j rest s t issued).strip run
        have eq := actor_step h j (FlatWorkStack.resumes j ++ rest) s t
        cases fired : fire h s t j with
        | none => rw [fired] at eq; exact (active.not_failed eq).elim
        | some triple =>
          obtain ⟨x,y,js⟩ := triple
          rw [fired] at eq
          obtain ⟨k,less,tail,rfl,suffix⟩ := active.pop eq
          have firing := fired_iff.mp fired
          obtain ⟨privateLog,publicLog,spawned⟩ := fired_facts firing
          obtain ⟨w,u,v,out,flat,wire,cells,left,right⟩ :=
            ih k (lt_of_lt_of_le less bound) (spawned _ (after_enter j b rest issued restValid)) suffix
              (book.read (FlatWorkStack.starts j))
          rw [← List.append_assoc] at flat
          refine ⟨FlatWorkStack.starts j ++ w,u,v,out,.deliver firing flat,?_,cells,?_,?_⟩
          · simpa [appendTrace,ports,List.map_append] using congrArg (ports (FlatWorkStack.starts j) ++ ·) wire
          · change u.inputs = s.inputs ++ sideLog false (event j s t :: tail.events)
            rw [sideLog_cons false _ _,left,privateLog,List.append_assoc]
          · change v.inputs = t.inputs ++ sideLog true (event j s t :: tail.events)
            rw [sideLog_cons true _ _,right,publicLog,List.append_assoc]

private theorem same_sides {x y u v : Side} (cells : Refinement.cells x y = Refinement.cells u v)
    (left : x.inputs = u.inputs) (right : y.inputs = v.inputs) : x = u ∧ y = v := by
  obtain ⟨xf,xs⟩ := x; obtain ⟨yf,ys⟩ := y; obtain ⟨uf,us⟩ := u; obtain ⟨vf,vs⟩ := v
  obtain rfl : xf = uf := funext (fun n => congrFun cells (.hidden n))
  obtain rfl : yf = vf := funext (fun n => congrFun cells (.visible n))
  cases left; cases right; exact ⟨rfl,rfl⟩

/-- The actual tagged delivery stack and the actual whole component scheduler have
the same rooted successes, without predictions or a supplied wire on the ideal side. -/
theorem agreement {h receiver message s t w u v} :
    (∃ groups, FlatWorkStack.Accepted h receiver message s t groups w u v) ↔
      ∃ events, .ok (⟨ports w,events⟩,Refinement.cells u v) ∈
          Whole.execute side (program h) (Refinement.cells s t) (request receiver message) ∧
        u.inputs = s.inputs ++ sideLog false events ∧ v.inputs = t.inputs ++ sideLog true events := by
  let job := Job.priv ⟨none,receiver,message⟩
  have valid : Valid false [.deliver job] := ⟨rfl,trivial⟩
  constructor
  · rintro ⟨_,flat⟩
    obtain ⟨es,whole,left,right⟩ := sound flat false valid
    exact ⟨es,Machine.mem_eval_iff.mpr whole,left,right⟩
  · rintro ⟨es,whole,left,right⟩
    obtain ⟨n,sized⟩ := bound (Machine.mem_eval_iff.mp whole) rfl
    obtain ⟨actual,x,y,book,flat,wire,cells,xlog,ylog⟩ :=
      complete valid (s := s) (t := t) sized Book.empty
    have sameWord : w = actual := List.map_injective_iff.mpr encode_injective wire
    subst actual
    obtain ⟨rfl,rfl⟩ := same_sides cells (left.trans xlog.symm) (right.trans ylog.symm)
    obtain ⟨forest,roots,exec,eq⟩ := FlatWorkStack.Run.forest (jobs := [job]) flat
    exact ⟨forest.groups,FlatWorkStack.private_root_flat_iff_forest.mpr ⟨forest,roots,exec,rfl,eq⟩⟩

end FlatWhole
end LEE.V041.FlatRefinement
