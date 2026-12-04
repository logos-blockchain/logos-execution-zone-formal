import ComponentGrouping

/-! # Filtering observations through routed composition

An observer can retain, translate, or suppress each mark. The next packet and
the state of each participant are independent of the observer's selection.
-/
set_option autoImplicit false
namespace LEE.Component.Routing

variable {I O X E S T : Type}

def filterResult (f : O → Option X) : Result I O E S → Result I X E S
  | .error e => .error e
  | .ok (b,s) => .ok (⟨b.events.filterMap f, b.next⟩, s)

def filterEvents (f : O → Option X) (p : Node I O E S) : Node I X E S :=
  fun s i => (p s i).map (filterResult f)

private theorem filter_prepend (f : O → Option X) (xs : List O) (out : Result I O E S) :
    filterResult f (prepend xs out) = prepend (xs.filterMap f) (filterResult f out) := by
  cases out with
  | error => rfl
  | ok pair => obtain ⟨b,s⟩ := pair; simp [filterResult, prepend]

private theorem filtered_run (f : O → Option X) {keep : I → Bool} {p : Node I O E S} {s i out}
    (run : Run keep p s i out) : Run keep (filterEvents f p) s i (filterResult f out) := by
  induction run with
  | reject mem => exact .reject (Part.mem_map (filterResult f) mem)
  | finish mem => exact .finish (Part.mem_map (filterResult f) mem)
  | leave mem outside => exact .leave (Part.mem_map (filterResult f) mem) outside
  | follow mem stays _ ih =>
    rw [filter_prepend]
    exact .follow (Part.mem_map (filterResult f) mem) stays ih

private theorem lift_ok {f : O → Option X} {p : Node I O E S} {s i xs next u}
    (mem : .ok (⟨xs,next⟩,u) ∈ filterEvents f p s i) :
    ∃ ys, .ok (⟨ys,next⟩,u) ∈ p s i ∧ ys.filterMap f = xs := by
  obtain ⟨ans, raw, eq⟩ := (Part.mem_map_iff _).mp mem
  cases ans with
  | error => contradiction
  | ok pair =>
    obtain ⟨⟨ys,n⟩,v⟩ := pair
    cases eq
    exact ⟨_,raw,rfl⟩

private theorem lift_run {f : O → Option X} {keep : I → Bool} {p : Node I O E S} {s i out}
    (run : Run keep (filterEvents f p) s i out) :
    ∃ raw, Run keep p s i raw ∧ filterResult f raw = out := by
  induction run with
  | reject mem =>
    obtain ⟨ans, raw, eq⟩ := (Part.mem_map_iff _).mp mem
    cases ans with
    | error e => exact ⟨_,.reject raw,eq⟩
    | ok => contradiction
  | finish mem =>
    obtain ⟨_,raw,rfl⟩ := lift_ok mem
    exact ⟨_,.finish raw,rfl⟩
  | leave mem outside =>
    obtain ⟨_,raw,rfl⟩ := lift_ok mem
    exact ⟨_,.leave raw outside,rfl⟩
  | follow mem stay _ ih =>
    obtain ⟨_,raw,rfl⟩ := lift_ok mem
    obtain ⟨_,tail,rfl⟩ := ih
    exact ⟨_,.follow raw stay tail,filter_prepend _ _ _⟩

/-- The driver treats event lists as observations only. Applying the observer
at each invocation preserves the entire partial result of the observed drive. -/
theorem filterEvents_drive (f : O → Option X) (keep : I → Bool) (p : Node I O E S) :
    filterEvents f (drive keep p) = drive keep (filterEvents f p) := by
  funext s i
  apply Part.ext
  intro out
  rw [filterEvents, Part.mem_map_iff, mem_drive_iff]
  constructor
  · rintro ⟨_,mem,rfl⟩
    exact filtered_run f (mem_drive_iff.mp mem)
  · intro run
    obtain ⟨raw,path,rfl⟩ := lift_run run
    exact ⟨_,mem_drive_iff.mpr path,rfl⟩

namespace Network

def observe (f : O → Option X) (n : Network I O E S) : Network I X E S :=
  ⟨n.owns, filterEvents f n.run⟩

theorem filter_mapState (f : O → Option X) (g : S → T) :
    filterResult (I := I) (E := E) f ∘ mapState g = mapState g ∘ filterResult f := by
  funext out
  cases out <;> rfl

theorem observe_dispatch (f : O → Option X) (a : Network I O E S) (b : Network I O E T) :
    observe f (a.dispatch b) = (observe f a).dispatch (observe f b) := by
  unfold observe
  congr 1
  funext st i
  cases ha : a.owns i <;> cases hb : b.owns i <;>
    simp [dispatch, filterEvents, ha, hb, Part.map_map, filter_mapState]
  rfl

/-- A binary group can filter its observations at either end of the join.
Internal calls and returns keep the same control flow in both executions. -/
theorem observe_join (f : O → Option X) (a : Network I O E S) (b : Network I O E T) :
    observe f (a.join b) = (observe f a).join (observe f b) := by
  change Network.mk _ (filterEvents f (drive (a.dispatch b).owns (a.dispatch b).run)) = _
  rw [filterEvents_drive]
  exact congrArg (fun n : Network I X E (S × T) => Network.mk n.owns (drive n.owns n.run))
    (observe_dispatch f a b)

end Network
end LEE.Component.Routing
