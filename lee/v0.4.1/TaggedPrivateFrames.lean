import TaggedPrivate

/-! Control decomposition for the tagged private stack. A saved caller has
its remaining predicted siblings, ordinary work after the public call, and
the older invocation. All functions in this module use only release types. -/
set_option autoImplicit false
namespace LEE.V041.Tagged.PrivateFrames
open WorkStack

inductive Scope where
  | root
  | inside (remaining : List Call) (jobs : List Job) (outer : Scope)

inductive Phase where
  | active (jobs : List Job) (scope : Scope)
  | waiting (remaining : List Call) (jobs : List Job) (scope : Scope)

def regular : Job → Prop
  | .priv d => ¬ FromPublic d
  | .pub _ => True

def noCallback (js : List Job) := ∀ j ∈ js, regular j

def Scope.good : Scope → Prop
  | .root => True
  | .inside row jobs outer => (∀ d ∈ row, FromPublic d) ∧ noCallback jobs ∧ outer.good

def Phase.good : Phase → Prop
  | .active jobs scope => noCallback jobs ∧ scope.good
  | .waiting row jobs scope => (∀ d ∈ row, FromPublic d) ∧ noCallback jobs ∧ scope.good

abbrev tasks (js : List Job) : List (Item PrivateCont) := js.map Item.deliver
abbrev predictions (row : List Call) : List (Item PrivateCont) := row.map (fun d => .deliver (.priv d))

def Scope.stack : Scope → List (Item PrivateCont)
  | .root => []
  | .inside row jobs outer => .resume .endPrivate :: predictions row ++ .resume .endPublic :: tasks jobs ++ outer.stack

def Phase.stack : Phase → List (Item PrivateCont)
  | .active js k => tasks js ++ k.stack
  | .waiting row js k => predictions row ++ .resume .endPublic :: tasks js ++ k.stack

/-- One rule per actual private delivery or continuation pop. -/
inductive Drive (h : Handler) : Phase → Side → Groups → List Token → Side → Prop where
  | done {s} : Drive h (.active [] .root) s [] [] s
  | localJob {d js k s u children gs w f} :
      dispatch h .hidden d s = some (u,children) →
      Drive h (.active (children ++ js) k) u gs w f →
      Drive h (.active (.priv d :: js) k) s gs w f
  | outward {d js k row gs s w f} : (∀ c ∈ row, FromPublic c) →
      Drive h (.waiting row js k) s gs w f →
      Drive h (.active (.pub d :: js) k) s (row::gs) (.toPublic d::w) f
  | callback {d row js k s u children gs w f} : FromPublic d →
      dispatch h .hidden d s = some (u,children) →
      Drive h (.active children (.inside row js k)) u gs w f →
      Drive h (.waiting (d::row) js k) s gs (.toPrivate d::w) f
  | closePublic {js k s gs w f} : Drive h (.active js k) s gs w f →
      Drive h (.waiting [] js k) s gs (.endPublic :: w) f
  | closePrivate {row js k s gs w f} : Drive h (.waiting row js k) s gs w f →
      Drive h (.active [] (.inside row js k)) s gs (.endPrivate :: w) f

theorem children_regular {h d s u children} (eq : dispatch h .hidden d s = some (u,children)) :
    noCallback children := by
  unfold dispatch at eq
  cases hr : h (.hidden d.receiver) d (s.state d.receiver) with
  | none => simp [hr] at eq
  | some r =>
    simp [hr] at eq
    rcases eq with ⟨_,rfl⟩
    intro j hit
    obtain ⟨⟨a,m⟩,_,rfl⟩ := List.mem_map.mp hit
    cases a <;> simp [regular,enqueue,FromPublic]

theorem regular_append {xs ys} (x : noCallback xs) (y : noCallback ys) : noCallback (xs++ys) :=
  fun j hit => (List.mem_append.mp hit).elim (x j) (y j)

def config (ph : Phase) (s : Side) (used : Groups) (out : List Token) : PrivateCfg :=
  ⟨ph.stack,s,⟨used.length,out⟩⟩

private theorem privateDispatch {d} (ordinary : ¬ FromPublic d) (h : Handler) (gs : Groups) (q : PrivateCfg) :
    privateDeliver h gs (.priv d) q = fire h .hidden d q := by
  cases e : d.sender with
  | none => simp [privateDeliver,e]
  | some a => cases a with
    | hidden => simp [privateDeliver,e]
    | visible n => exact False.elim (ordinary ⟨n,e⟩)

theorem Drive.toGraph {h ph s gs w f} (run : Drive h ph s gs w f) (good : ph.good)
    (used : Groups) (out : List Token) :
    Graph (privateStep h (used ++ gs)) (config ph s used out) (.ok (out++w,f)) := by
  induction run generalizing used out with
  | done => apply Graph.stop; simp [config,Phase.stack,Scope.stack,privateStep,step]
  | @localJob d js k s u children gs w f hit _ ih =>
    have ⟨valid,older⟩ := good
    have next := ih ⟨regular_append (children_regular hit) (fun j m => valid j (by simp [m])),older⟩ used out
    apply Graph.next _ next
    have reg := valid (.priv d) (by simp)
    simp [config,Phase.stack,privateStep,step,privateDispatch reg,fire,hit]
  | @outward d js k row gs s w f valid _ ih =>
    have ⟨jobs,older⟩ := good
    have next := ih ⟨valid,(fun j m => jobs j (by simp [m])),older⟩ (used++[row]) (out++[.toPublic d])
    simp only [List.append_assoc,List.singleton_append] at next
    apply Graph.next _ next
    have push := (push_predictions_iff (row := row) (stack := Item.resume PrivateCont.endPublic :: tasks js ++ k.stack)).mpr ⟨valid,rfl⟩
    simp [tasks] at push
    simp [config,Phase.stack,privateStep,step,privateDeliver,push,tasks,predictions]
  | @callback d row js k s u children gs w f pub hit _ ih =>
    have ⟨valid,job,older⟩ := good
    obtain ⟨n,hn⟩ := pub
    have next := ih ⟨children_regular hit,fun c m => valid c (by simp [m]),job,older⟩ used (out++[.toPrivate d])
    simp only [List.append_assoc,List.singleton_append] at next
    apply Graph.next _ next
    simp [config,Phase.stack,Scope.stack,privateStep,step,privateDeliver,hn,fire,hit]
  | closePublic _ ih =>
    have next := ih good.2 used (out++[.endPublic])
    simp only [List.append_assoc,List.singleton_append] at next
    apply Graph.next _ next
    rfl
  | closePrivate _ ih =>
    have next := ih good.2 used (out++[.endPrivate])
    simp only [List.append_assoc,List.singleton_append] at next
    apply Graph.next _ next
    rfl


theorem ofFuel {h ph s gs f total} (good : ph.good) (used : Groups) (out : List Token)
    (n : Nat) (ok : fuel (privateStep h (used++gs)) n (config ph s used out) = some (.ok (total,f))) :
    ∃ w, total = out++w ∧ Drive h ph s gs w f := by
  induction n generalizing ph s gs used out with
  | zero => cases ok
  | succ n ih =>
    cases ph with
    | active jobs k =>
      have ⟨valid,older⟩ := good
      cases jobs with
      | nil =>
        cases k with
        | root =>
          cases gs with
          | nil =>
            simp [fuel,config,Phase.stack,Scope.stack,privateStep,step] at ok
            obtain ⟨rfl,rfl⟩ := ok
            exact ⟨[],by simp,.done⟩
          | cons => simp [fuel,config,Phase.stack,Scope.stack,privateStep,step] at ok
        | inside row js k =>
          have tail : fuel (privateStep h (used++gs)) n
              (config (.waiting row js k) s used (out++[.endPrivate])) = some (.ok (total,f)) := ok
          obtain ⟨w,hw,run⟩ := ih (ph := .waiting row js k) older used _ tail
          exact ⟨_,by simpa using hw,.closePrivate run⟩
      | cons j jobs =>
        have rest : noCallback jobs := fun j m => valid j (by simp [m])
        cases j with
        | priv d =>
          have plain := valid (.priv d) (by simp)
          cases hit : dispatch h .hidden d s with
          | none => simp [fuel,config,Phase.stack,privateStep,step,privateDispatch plain,fire,hit] at ok
          | some pair =>
            obtain ⟨u,children⟩ := pair
            have tail : fuel (privateStep h (used++gs)) n
                (config (.active (children++jobs) k) u used out) = some (.ok (total,f)) := by
              simpa [fuel,config,Phase.stack,privateStep,step,privateDispatch plain,fire,hit,tasks] using ok
            obtain ⟨w,hw,run⟩ := ih (ph := .active (children++jobs) k) ⟨regular_append (children_regular hit) rest,older⟩ used out tail
            exact ⟨_,hw,.localJob hit run⟩
        | pub d =>
          cases gs with
          | nil => simp [fuel,config,Phase.stack,privateStep,step,privateDeliver,List.getElem?_eq_none (Nat.le_refl used.length)] at ok
          | cons row gs =>
            let stack := Item.resume PrivateCont.endPublic :: tasks jobs ++ k.stack
            cases push : pushPredictions row.reverse stack with
            | error e =>
              simp [stack,tasks] at push
              simp [fuel,config,Phase.stack,privateStep,step,privateDeliver,push,tasks] at ok
            | ok st =>
              obtain ⟨allowed,rfl⟩ := push_predictions_iff.mp push
              simp [stack,tasks] at push
              have tail : fuel (privateStep h ((used++[row])++gs)) n
                  (config (.waiting row jobs k) s (used++[row]) (out++[.toPublic d])) = some (.ok (total,f)) := by
                simpa [fuel,config,Phase.stack,privateStep,step,privateDeliver,push,tasks,predictions] using ok
              obtain ⟨w,hw,run⟩ := ih (ph := .waiting row jobs k) ⟨allowed,rest,older⟩ _ _ tail
              exact ⟨_,by simpa using hw,.outward allowed run⟩
    | waiting row js k =>
      have ⟨valid,job,older⟩ := good
      cases row with
      | nil =>
        have tail : fuel (privateStep h (used++gs)) n
            (config (.active js k) s used (out++[.endPublic])) = some (.ok (total,f)) := ok
        obtain ⟨w,hw,run⟩ := ih (ph := .active js k) ⟨job,older⟩ _ _ tail
        exact ⟨_,by simpa using hw,.closePublic run⟩
      | cons d row =>
        obtain ⟨a,ha⟩ := valid d (by simp)
        cases hit : dispatch h .hidden d s with
        | none => simp [fuel,config,Phase.stack,privateStep,step,privateDeliver,ha,fire,hit] at ok
        | some pair =>
          obtain ⟨u,children⟩ := pair
          have tail : fuel (privateStep h (used++gs)) n
              (config (.active children (.inside row js k)) u used (out++[.toPrivate d])) = some (.ok (total,f)) := by
            simpa [fuel,config,Phase.stack,Scope.stack,privateStep,step,privateDeliver,ha,fire,hit,tasks] using ok
          obtain ⟨w,hw,run⟩ := ih (ph := .active children (.inside row js k)) ⟨children_regular hit,fun c m => valid c (by simp [m]),job,older⟩ _ _ tail
          exact ⟨_,by simpa using hw,.callback ⟨_,ha⟩ hit run⟩

theorem private_iff_drive {h r m s gs w f} :
    .ok (w,f) ∈ privateRun h r m s gs ↔ Drive h (.active [.priv ⟨none,r,m⟩] .root) s gs w f := by
  let ph := Phase.active [.priv ⟨none,r,m⟩] .root
  have good : ph.good := ⟨by simp [noCallback,regular,FromPublic],trivial⟩
  constructor
  · intro accepted
    obtain ⟨n,ok⟩ := private_iff_fuel.mp accepted
    obtain ⟨_,hw,run⟩ := ofFuel good [] [] n (gs := gs) ok
    simpa [hw] using run
  · intro run
    exact mem_eval_iff.mpr (run.toGraph good [] [])

end LEE.V041.Tagged.PrivateFrames
