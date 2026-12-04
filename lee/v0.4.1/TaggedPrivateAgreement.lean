import TaggedPrivateTurns

/-! Successful eager tagged private execution and the saved-row burst
interpreter coincide for the full word, all private cells and the ordered
handler pre-states. Guessed rows can contain invalid entries. Only successful
runs satisfy the universal row precondition needed by the comparison. -/
set_option autoImplicit false
namespace LEE.V041.Tagged
open WorkStack FlatRefinement FlatSplit PrivateFrames PrivateTurns
open Component (Task)

private abbrev frame (j : Job) : Task Actor Nat := .issue (toDelivery j)
private def Scope.tasks : Scope → List (Task Actor Nat)
  | .root => []
  | .inside _ js k => .sendReturn :: .awaitReturn :: js.map frame ++ Scope.tasks k
private def Scope.saved : Scope → Groups
  | .root => []
  | .inside row _ k => row :: Scope.saved k

private def guestState (jobs : List (Task Actor Nat)) (s : Side) : PrivateState :=
  ⟨jobs,(localState false s).cells⟩

private theorem tick_hit {h d s u children} (step : dispatch h .hidden d s = some (u,children))
    (tail : List (Task Actor Nat)) :
    guestTick h false (guestState (frame (.priv d) :: tail) s) =
      .next (some (toDelivery (.priv d),s.state d.receiver)) (guestState (children.map frame ++ tail) u) := by
  unfold dispatch at step
  cases hr : h (.hidden d.receiver) d (s.state d.receiver) with
  | none => simp [hr] at step
  | some r =>
    simp [hr] at step
    obtain ⟨rfl,rfl⟩ := step
    change (match dispatch h .hidden d ⟨s.state,[]⟩ with
      | none => Component.Tick.fail (Component.Failure.handler ())
      | some (n,js) => Component.Tick.next (some (toDelivery (.priv d),s.state d.receiver))
          (guestState (js.map frame ++ tail) n)) = _
    simp [dispatch,hr,guestState,localState]

private theorem tick_miss {h d s} (step : dispatch h .hidden d s = none) (tail : List (Task Actor Nat)) :
    guestTick h false (guestState (frame (.priv d) :: tail) s) = .fail (.handler ()) := by
  have failed : dispatch h .hidden d ⟨s.state,[]⟩ = none := by
    unfold dispatch at *
    cases hr : h (.hidden d.receiver) d (s.state d.receiver) <;> simp_all
  change (match dispatch h .hidden d ⟨s.state,[]⟩ with
    | none => Component.Tick.fail (Component.Failure.handler ())
    | some (n,js) => Component.Tick.next (some (toDelivery (.priv d),s.state d.receiver))
        (guestState (js.map frame ++ tail) n)) = _
  rw [failed]

private theorem observed {h d s u children} (step : dispatch h .hidden d s = some (u,children)) :
    u.inputs = s.inputs ++ [logEntry (toDelivery (.priv d),s.state d.receiver)] := by
  unfold dispatch at step
  cases hr : h (.hidden d.receiver) d (s.state d.receiver) with
  | none => simp [hr] at step
  | some r => simp [hr] at step; obtain ⟨rfl,_⟩ := step; rfl

private def agrees (h : Handler) (ph : Phase) (s : Side) (gs : Groups) (w : List Token) (f : Side) :=
  ∃ es, (match ph with
    | .active js k => Go h true (guestState (js.map frame ++ Scope.tasks k) s) ⟨gs,Scope.saved k⟩ w es (localState false f)
    | .waiting row js k => Go h false (guestState (.awaitReturn :: js.map frame ++ Scope.tasks k) s)
        ⟨gs,row :: Scope.saved k⟩ w es (localState false f)) ∧ f.inputs = s.inputs ++ es.map logEntry

private theorem Drive.agrees {h ph s gs w f} (run : Drive h ph s gs w f) : agrees h ph s gs w f := by
  induction run with
  | done => exact ⟨[],.done rfl,by simp⟩
  | @localJob d js k s u children gs w f hit _ ih =>
    obtain ⟨es,next,logs⟩ := ih
    refine ⟨(toDelivery (.priv d),s.state d.receiver)::es ,.next (es := es) (tick_hit hit _) ?_,?_⟩
    · simpa [List.map_append,List.append_assoc] using next
    · simpa [observed hit,List.append_assoc] using logs
  | outward _ _ ih =>
    obtain ⟨es,next,logs⟩ := ih
    exact ⟨_,.outward rfl next,logs⟩
  | @callback d row js k s u children gs w f pub hit _ ih =>
    obtain ⟨es,next,logs⟩ := ih
    obtain ⟨n,hn⟩ := pub
    refine ⟨(toDelivery (.priv d),s.state d.receiver)::es,.callback ⟨_,hn⟩ (.incoming (a := .visible n) hn (by simp [side,Refinement.publicSide]) rfl)
      (.next (es := es) (tick_hit hit _) ?_),?_⟩
    · simpa [Scope.tasks,Scope.saved] using next
    · simpa [observed hit,List.append_assoc] using logs
  | closePublic _ ih =>
    obtain ⟨es,next,logs⟩ := ih
    exact ⟨_,.closePublic .returned next,logs⟩
  | closePrivate _ ih =>
    obtain ⟨es,next,logs⟩ := ih
    exact ⟨_,.closePrivate rfl next,logs⟩


private def validRows (gs : Groups) := ∀ row ∈ gs, ∀ d ∈ row, FromPublic d

private theorem valid_cons {r rs} : validRows (r::rs) ↔ (∀ d ∈ r, FromPublic d) ∧ validRows rs := by
  simp [validRows]

private theorem Go.valid {h b s q w es u} (run : Go h b s q w es u) : validRows q.unopened ∧ validRows q.saved := by
  induction run with
  | done | idle => simp [validRows]
  | next _ _ ih | closePrivate _ _ ih => exact ih
  | outward _ _ ih =>
    obtain ⟨rows,older⟩ := valid_cons.mp ih.2
    exact ⟨valid_cons.mpr ⟨rows,ih.1⟩,older⟩
  | callback pub _ _ ih =>
    obtain ⟨row,older⟩ := valid_cons.mp ih.2
    exact ⟨ih.1,valid_cons.mpr ⟨by simpa [pub] using row,older⟩⟩
  | closePublic _ _ ih => exact ⟨ih.1,valid_cons.mpr ⟨by simp,ih.2⟩⟩

private inductive View (h : Handler) (q : Cursor) (w : List Token) (es : List Event) (u : PrivateState) :
    Component.Tick Event BoundaryPort (Component.Failure Unit) PrivateState → Prop where
  | finish {s} : q = ⟨[],[]⟩ → w = [] → es = [] → u = s → View h q w es u (.done s)
  | more {x s tail} : es = x.toList ++ tail → Go h true s q w tail u → View h q w es u (.next x s)
  | outward {delivery d s row gs tail} : delivery = toDelivery (.pub d) → q.unopened = row::gs → w = .toPublic d::tail →
      Go h false s ⟨gs,row::q.saved⟩ tail es u →
      View h q w es u (.yield (.call delivery) s)
  | returned {s tail} : w = .endPrivate::tail → Go h false s q tail es u → View h q w es u (.yield .returned s)

private theorem Go.view {h s q w es u} (run : Go h true s q w es u) : View h q w es u (guestTick h false s) := by
  cases run with
  | done hit => rw [hit]; exact .finish rfl rfl rfl rfl
  | next hit rest => rw [hit]; exact .more rfl rest
  | outward hit rest => rw [hit]; exact .outward rfl rfl rfl rest
  | closePrivate hit rest => rw [hit]; exact .returned rfl rest

private theorem sameSide {s f : Side} (cells : localState false f = guestState [] s) (logs : f.inputs = s.inputs) :
    f = s := by
  have c : f.state = s.state := by
    funext i
    exact congrArg (fun x : PrivateState => x.cells ⟨.hidden i,rfl⟩) cells
  cases s; cases f; congr

private theorem invertGo {h : Handler} {n : Nat} : ∀ {ph s gs w es f}, w.length+es.length = n →
    (match ph with
    | Phase.active js k => Go h true (guestState (js.map frame ++ Scope.tasks k) s) ⟨gs,Scope.saved k⟩ w es (localState false f)
    | .waiting row js k => Go h false (guestState (.awaitReturn :: js.map frame ++ Scope.tasks k) s)
        ⟨gs,row :: Scope.saved k⟩ w es (localState false f)) →
    f.inputs = s.inputs ++ es.map logEntry → Drive h ph s gs w f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ph s gs w es f size run logs
    cases ph with
    | active js k =>
      change Go h true _ _ _ _ _ at run
      have view := Go.view run
      cases js with
      | nil =>
        cases k with
        | root =>
          change View _ _ _ _ _ (.done (guestState [] s)) at view
          cases view with
          | finish q word events cells =>
            cases q; subst w es
            have eq := sameSide cells (by simpa using logs)
            subst f; exact .done
        | inside row js k =>
          change View _ _ _ _ _ (.yield .returned _) at view
          cases view with
          | returned eq tail =>
            subst w
            exact .closePrivate (ih _ (by simp at size; omega) (ph := .waiting row js k) rfl tail logs)
      | cons j js =>
        cases j with
        | priv d =>
          change View _ _ _ _ _ (guestTick h false (guestState (frame (.priv d) :: (js.map frame ++ Scope.tasks k)) s)) at view
          cases hit : dispatch h .hidden d s with
          | none =>
            rw [tick_miss hit _] at view
            cases view
          | some pair =>
            obtain ⟨u,children⟩ := pair
            rw [tick_hit hit _] at view
            cases view with
            | @more _ _ tail eq next =>
              subst es
              apply Drive.localJob hit
              apply ih (w.length + tail.length) (by simp at size; omega) (ph := .active (children++js) k) rfl
              · simpa [List.map_append,List.append_assoc] using next
              · simpa [observed hit,List.append_assoc] using logs
        | pub d =>
          change View _ _ _ _ _ (.yield (.call (toDelivery (.pub d))) _) at view
          cases view with
          | @outward _ other _ row rest word actual eq wheq tail =>
            have same : d = other := congrArg toCall actual
            subst other
            simp only at eq
            subst gs w
            apply Drive.outward (valid_cons.mp (Go.valid run).1).1
            exact ih _ (by simp at size; omega) (ph := .waiting _ js k) rfl tail logs
    | waiting row js k =>
      change Go h false _ _ _ _ _ at run
      cases row with
      | nil =>
        cases run with
        | closePublic enter next =>
          cases enter
          exact .closePublic (ih _ (by simp at size; omega) (ph := .active js k) rfl next logs)
      | cons d row =>
        cases run with
        | callback pub enter next =>
          cases enter with
          | incoming sender away home =>
            have view := Go.view next
            change View _ _ _ _ _ (guestTick h false (guestState (frame (.priv d) :: .sendReturn :: .awaitReturn :: (js.map frame ++ Scope.tasks k)) s)) at view
            cases hit : dispatch h .hidden d s with
            | none => rw [tick_miss hit _] at view; cases view
            | some pair =>
              obtain ⟨u,children⟩ := pair
              rw [tick_hit hit _] at view
              cases view with
              | @more _ _ tail eq child =>
                subst es
                apply Drive.callback pub hit
                apply ih _ _ (ph := .active children (.inside row js k)) (es := tail) rfl
                · simpa [Scope.tasks,Scope.saved] using child
                · simpa [observed hit,List.append_assoc] using logs
                · simp at size; omega

theorem private_success_iff {h r m s gs w u} :
    .ok (w,u) ∈ privateRun h r m s gs ↔ PrivatePart h r m s gs w u := by
  rw [PrivateFrames.private_iff_drive]
  constructor
  · intro run
    obtain ⟨es,go,logs⟩ := Drive.agrees run
    have root : Start h (some (.start (request r m))) (localState false s) ⟨gs,[]⟩ w es (localState false u) :=
      ⟨_,.root rfl,go⟩
    obtain ⟨chunks,rfl,ready⟩ := start_iff.mp root
    exact ⟨chunks,ready,logs⟩
  · rintro ⟨chunks,ready,logs⟩
    obtain ⟨a,enter,go⟩ := prepare_start ready
    cases enter
    exact invertGo (ph := .active [.priv ⟨none,r,m⟩] .root) (es := chunks.flatten) rfl go logs

end LEE.V041.Tagged
