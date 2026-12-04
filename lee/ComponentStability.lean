import ComponentPartition
import ComponentLocality

/-! # Reusing a prepared side at a later state of its peer

A directed wire includes every call and return. Fixing it and the starting
local state determines every burst and the entire final local state of that
side. The live peer checks that same wire against its own current state.
-/
set_option autoImplicit false
namespace LEE.Component
namespace Plays
variable {R W O E T : Type} {b : Bool} {p : Open (Input R W) (Burst W O) E T}

/-- Determinism holds for the local play alone, including each empty burst. -/
theorem unique {i s w xs u ys v} (first : Plays b p i s w xs u)
    (second : Plays b p i s w ys v) : xs = ys ∧ u = v := by
  induction first generalizing ys v with
  | idle => cases second; exact ⟨rfl,rfl⟩
  | receive _ ih =>
    cases second with
    | receive tail => exact ih tail
  | finish fired =>
    cases second with
    | finish live =>
      cases Part.mem_unique fired live
      exact ⟨rfl,rfl⟩
  | send fired _ ih =>
    cases second with
    | send live rest =>
      cases Part.mem_unique fired live
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

end Plays
namespace Stability
variable {R W O E : Type} {S : Bool → Type}

/-- Freeze one side's actual successful play. At any initial peer state, a
specified joint success on its wire occurs exactly when the peer accepts the
wire and the supplied observations and final states match both local plays. -/
theorem prepared_iff {p : Endpoints R W O E S} {route : R → Bool} {r s u wire mine prepared events}
    (frozen : Plays (route r) (p (route r)) (some (.start r)) (s (route r)) wire mine prepared) :
    .ok (⟨wire,events⟩,u) ∈ interact p route s r ↔
      u (route r) = prepared ∧ ∃ live,
        Plays (!(route r)) (p (!(route r))) none (s (!(route r))) wire live (u (!(route r))) ∧
        events = weave mine live := by
  rw [mem_interact_ok_iff_plays]
  constructor
  · rintro ⟨xs,ys,left,right,observed⟩
    obtain ⟨rfl,eq⟩ := left.unique frozen
    exact ⟨eq,ys,right,observed⟩
  · rintro ⟨eq,ys,right,observed⟩
    exact ⟨mine,ys,eq ▸ frozen,right,observed⟩

/-- With live outputs left open, peer acceptance is the exact criterion for
the prepared wire to succeed. The frozen side may have made any number of
callbacks through this peer. -/
theorem prepared_wire_iff {p : Endpoints R W O E S} {route : R → Bool} {r s wire mine prepared}
    (frozen : Plays (route r) (p (route r)) (some (.start r)) (s (route r)) wire mine prepared) :
    (∃ events u, .ok (⟨wire,events⟩,u) ∈ interact p route s r) ↔
      ∃ live v, Plays (!(route r)) (p (!(route r))) none (s (!(route r))) wire live v := by
  constructor
  · rintro ⟨_,_,run⟩
    obtain ⟨_,live,peer,_⟩ := (prepared_iff frozen).mp run
    exact ⟨live,_,peer⟩
  · rintro ⟨live,v,peer⟩
    let u := putSide (putSide s (route r) prepared) (!(route r)) v
    refine ⟨weave mine live,u,(prepared_iff frozen).mpr ⟨?_,live,?_,rfl⟩⟩
    · dsimp [u]
      generalize tag : route r = b at *
      cases b <;> simp [putSide]
    · simpa [u] using peer

variable {A M X F : Type} {Cell : A → Type} [DecidableEq A]

/-- For independently saturated actor families, the other head may contain
arbitrary changes to public cells. Reusing the frozen play requires the same
starting private cells. Its final cells and ordered bursts remain fixed. -/
theorem prepared_whole_iff (side : A → Bool) (h : Handlers A M X F Cell)
    (old live final : Whole.Cells Cell) (r : Request A M) (w : List (Bool × Port (Delivery A M)))
    (mine : List (List (Delivery A M × X))) (privateFinal : SideState side (side r.target) M Cell)
    (events : List (Delivery A M × X))
    (frozen : Plays (side r.target) (sessionEndpoints side h (side r.target)) (some (.start r))
      (Partition.initial side old (side r.target)) w mine privateFinal)
    (privateInput : Partition.initial (M := M) side live (side r.target) =
      Partition.initial side old (side r.target)) :
    .ok (⟨w,events⟩,final) ∈ Whole.execute side h live r ↔
      Partition.initial side final (side r.target) = privateFinal ∧ ∃ theirs,
        Plays (!(side r.target)) (sessionEndpoints side h (!(side r.target))) none
          (Partition.initial side live (!(side r.target))) w theirs
          (Partition.initial side final (!(side r.target))) ∧ events = weave mine theirs := by
  apply (Partition.partition_iff side h live final r w events).trans
  have keep := privateInput.symm ▸ frozen
  constructor
  · rintro ⟨xs,ys,left,right,seen⟩
    obtain ⟨rfl,eq⟩ := left.unique keep
    exact ⟨eq,ys,right,seen⟩
  · rintro ⟨eq,ys,right,seen⟩
    exact ⟨mine,ys,eq ▸ keep,right,seen⟩

/-- Agreement on the successful run's public footprint suffices for the live
peer to accept the prepared wire. Every initially private cell remains fixed.
The live public result retains unrelated changes outside the footprint. -/
theorem public_footprint_suffices {side : A → Bool} {h : Handlers A M X F Cell}
    {old final : Whole.Cells Cell} {r : Request A M} {tr : Whole.Trace A M X}
    (success : .ok (tr,final) ∈ Whole.execute side h old r) (live : Whole.Cells Cell)
    (saved : ∀ a, side a = side r.target → old a = live a)
    (visited : ∀ a ∈ Locality.activated tr.events, side a ≠ side r.target → old a = live a) :
    ∃ mine theirs,
      Plays (side r.target) (sessionEndpoints side h (side r.target)) (some (.start r))
        (Partition.initial side old (side r.target)) tr.wire mine
        (Partition.initial side final (side r.target)) ∧
      Plays (!(side r.target)) (sessionEndpoints side h (!(side r.target))) none
        (Partition.initial side live (!(side r.target))) tr.wire theirs
        (Partition.initial side (Locality.frame (Locality.activated tr.events) final live) (!(side r.target))) ∧
      tr.events = weave mine theirs := by
  obtain ⟨mine,_,frozen,_,_⟩ :=
    (Partition.partition_iff side h old final r tr.wire tr.events).mp success
  have replayed := Locality.replay success live (fun a ha => by
    by_cases home : side a = side r.target
    · exact saved a home
    · exact visited a ha home)
  have same : Partition.initial (M := M) side live (side r.target) =
      Partition.initial side old (side r.target) := by
    apply congrArg (SideState.mk [])
    funext a
    exact (saved a a.property).symm
  obtain ⟨_,theirs,peer,seen⟩ :=
    (prepared_whole_iff side h old live _ r _ _ _ _ frozen same).mp replayed
  exact ⟨mine,theirs,frozen,peer,seen⟩

end Stability
end LEE.Component
