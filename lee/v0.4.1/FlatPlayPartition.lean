import FlatRefinementCore

/-! # The two typed local plays of a release-adapted ideal execution

Each committed activation belongs to the side that actually ran its handler.
Filtering the interleaved burst sequence therefore recovers both local input
logs, even when whole subtrees contain no observation from the other side.
-/
set_option autoImplicit false
namespace LEE.V041.FlatRefinement
open WorkStack (Actor Side)
open Component (Delivery Plays Request)

private def Home (b : Bool) (xs : List Event) := ∀ e ∈ xs, side e.1.target = b

private theorem tick_home {h : WorkStack.Handler} {b s e u}
    (step : Component.localTick side b (S := fun _ => Nat) (fun a => program h a.val) s =
      .next (some e) u) : side e.1.target = b := by
  obtain ⟨stack,cells⟩ := s
  cases stack with
  | nil => cases step
  | cons t rest =>
    cases t with
    | sendReturn | awaitReturn => cases step
    | issue d =>
      by_cases home : side d.target = b
      · rw [Component.localTick_issue_home _ _ _ _ _ _ home] at step
        cases fired : program h d.target (cells ⟨d.target,home⟩) d with
        | error => simp [fired] at step
        | ok pair =>
          obtain ⟨r,v⟩ := pair
          simp [fired] at step
          obtain ⟨rfl,_⟩ := step
          exact home
      · rw [Component.localTick_issue_foreign _ _ _ _ _ _ home] at step
        contradiction

private theorem local_home {h : WorkStack.Handler} {b s out}
    (run : Component.LocalRun (Component.localTick side b (S := fun _ => Nat) (fun a => program h a.val)) s out) :
    ∀ burst u, out = .ok (burst,u) → Home b burst.events := by
  induction run with
  | done | yield => rintro _ _ ⟨⟩; simp [Home]
  | fail => intro _ _ eq; contradiction
  | @next q ev q' out step _ ih =>
    intro burst u eq
    cases out with
    | error => contradiction
    | ok pair =>
      obtain ⟨nextState,v⟩ := pair
      cases eq
      intro e mem
      rcases List.mem_append.mp mem with head | tail
      · cases ev with
        | none => contradiction
        | some val => obtain rfl : e = val := List.mem_singleton.mp head; exact tick_home step
      · exact ih _ _ rfl e tail

private theorem saturated_home {h : WorkStack.Handler} {b s i xs n u}
    (mem : .ok (⟨xs,n⟩,u) ∈ Component.sessionEndpoints side (program h) b s i) : Home b xs := by
  have run := (Component.mem_saturate_iff ..).mp mem
  cases ack : Component.acceptInput (E := Unit) side b s i with
  | error => simp [ack] at run
  | ok active =>
    rw [ack] at run
    exact local_home run _ _ rfl

private theorem play_home {h : WorkStack.Handler} {b s i w chunks u}
    (p : Plays b (Component.sessionEndpoints side (program h) b) i s w chunks u) :
    ∀ xs ∈ chunks, Home b xs := by
  induction p with
  | idle => simp
  | receive _ ih => exact ih
  | finish mem => simpa using saturated_home mem
  | send mem _ ih =>
    intro xs incl
    rcases List.mem_cons.mp incl with rfl | tail
    · exact saturated_home mem
    · exact ih _ tail

private def onSide (b : Bool) (e : Event) := side e.1.target == b

private theorem filter_home {b : Bool} {xs : List Event} (home : Home b xs) :
    xs.filter (onSide b) = xs ∧ xs.filter (onSide (!b)) = [] := by
  constructor
  · apply List.filter_eq_self.mpr
    intro e mem
    simp [onSide,home e mem]
  · apply List.filter_eq_nil_iff.mpr
    intro e mem
    simp [onSide,home e mem]

private theorem weave_sides (b : Bool) (mine theirs : List (List Event))
    (left : ∀ xs ∈ mine, Home b xs) (right : ∀ xs ∈ theirs, Home (!b) xs) :
    (Component.weave mine theirs).filter (onSide b) = mine.flatten ∧
    (Component.weave mine theirs).filter (onSide (!b)) = theirs.flatten := by
  match mine with
  | [] =>
    have home : Home (!b) theirs.flatten := by
      intro e he
      obtain ⟨xs,incl,mem⟩ := List.mem_flatten.mp he
      exact right xs incl e mem
    have both := filter_home home
    simpa [Component.weave] using And.intro both.2 both.1
  | xs :: rest =>
    obtain ⟨keeps,drops⟩ := filter_home (left xs (by simp))
    have smaller := weave_sides (!b) theirs rest right (by
      intro ys incl
      simpa using left ys (List.mem_cons_of_mem _ incl))
    simpa [Component.weave, List.filter_append, keeps, drops] using
      And.intro (congrArg (xs ++ ·) smaller.2) smaller.1
termination_by mine.length + theirs.length
decreasing_by simp_wf; omega


/-- Both checks use the exact same boundary word. Only the private endpoint
receives the root. Each endpoint checks its own initial and final store and log. -/
theorem whole_iff_sideAccepts (h : WorkStack.Handler) (receiver message : Nat)
    (s t : Side) (w : List WorkStack.Token) (s' t' : Side) :
    (∃ events, .ok (⟨ports w,events⟩, Refinement.cells s' t') ∈
        Component.Whole.execute side (program h) (Refinement.cells s t) (request receiver message) ∧
      s'.inputs = s.inputs ++ sideLog false events ∧ t'.inputs = t.inputs ++ sideLog true events) ↔
      SideAccepts h false (some (request receiver message)) s w s' ∧
      SideAccepts h true none t w t' := by
  have parts (events : List Event) :
      .ok (⟨ports w,events⟩,Refinement.cells s' t') ∈
          Component.Whole.execute side (program h) (Refinement.cells s t) (request receiver message) ↔
        ∃ mine theirs,
          Plays false (Component.sessionEndpoints side (program h) false) (some (.start (request receiver message)))
            (localState false s) (ports w) mine (localState false s') ∧
          Plays true (Component.sessionEndpoints side (program h) true) none
            (localState true t) (ports w) theirs (localState true t') ∧ events = Component.weave mine theirs := by
    have part := Component.Partition.partition_iff side (program h)
      (Refinement.cells s t) (Refinement.cells s' t') (request receiver message) (ports w) events
    simpa [request, side, Refinement.publicSide, initial_local] using part
  have logs {mine theirs} (left : ∀ xs ∈ mine, Home false xs) (right : ∀ xs ∈ theirs, Home true xs) :
      sideLog false (Component.weave mine theirs) = mine.flatten.map logEntry ∧
      sideLog true (Component.weave mine theirs) = theirs.flatten.map logEntry := by
    obtain ⟨priv,pub⟩ := weave_sides false mine theirs left right
    exact ⟨congrArg (List.map logEntry) priv,congrArg (List.map logEntry) pub⟩
  constructor
  · rintro ⟨events,run,hs,ht⟩
    obtain ⟨mine,theirs,left,right,rfl⟩ := (parts events).mp run
    obtain ⟨priv,pub⟩ := logs (play_home left) (play_home right)
    exact ⟨⟨mine,left,by simpa only [priv] using hs⟩,
           ⟨theirs,right,by simpa only [pub] using ht⟩⟩
  · rintro ⟨⟨mine,left,hs⟩,⟨theirs,right,ht⟩⟩
    refine ⟨_,(parts _).mpr ⟨mine,theirs,left,right,rfl⟩,?_,?_⟩
    · simpa only [(logs (play_home left) (play_home right)).1] using hs
    · simpa only [(logs (play_home left) (play_home right)).2] using ht

end LEE.V041.FlatRefinement
