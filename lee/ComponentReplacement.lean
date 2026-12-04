import ComponentSaturationHom
import ComponentPartition

/-! # Replacement of actor implementations in the synchronous ideal

Each actor may use a different state type and a different representation map.
The proofs compose local dispatch, saturation and interaction before applying
the exact-wire partition law to the independently specified whole executor.
-/
set_option autoImplicit false
namespace LEE.Component

variable {A M O E : Type} {S T : A → Type}

theorem embed_hom {I V F X Y : Type} {h : X → I → Except F (V × X)} {g : Y → I → Except F (V × Y)}
    (φ : Mealy.Hom h g) : Commutes φ.f (embed h) (embed g) := by
  intro s i
  exact congrArg Part.some (Mealy.hom_step φ s i)

/-- Both saturated sides may change representation, including while they hold
pending continuations. The wire and all observations are preserved. -/
theorem split_hom [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S) (g : Handlers A M O E T)
    (homs : (a : A) → Mealy.Hom (h a) (g a)) :
    Commutes (mapCells (fun b => mapSideState side b (fun a => (homs a).f)))
      (interact (sessionEndpoints side h) (fun r => side r.target))
      (interact (sessionEndpoints side g) (fun r => side r.target)) :=
  interact_hom _ _ _ (fun b => saturate_hom side b h g homs) _

private def join (side : A → Bool) (s : PairState (fun b => SideState side b M S)) : Whole.Cells S :=
  fun a => (s (side a)).cells ⟨a, rfl⟩

private theorem join_interact [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S)
    (c : Whole.Cells S) (r : Request A M) :
    Part.map (mapState (join side)) (interact (sessionEndpoints side h) (fun root => side root.target)
      (Partition.initial side c) r) = Whole.execute side h c r := by
  rw [Partition.partial_partition, Part.map_map]
  apply Part.map_id'
  intro out
  cases out with
  | error => rfl
  | ok pair => rcases pair with ⟨t, final⟩; rfl

/-- Every rooted execution commutes with a family of Mathlib coalgebra
homomorphisms. The result includes the exact wire, stamped activation sequence
and final cells. Equality in `Part` includes rejection and divergence. -/
theorem whole_hom [DecidableEq A] (side : A → Bool) (h : Handlers A M O E S) (g : Handlers A M O E T)
    (homs : (a : A) → Mealy.Hom (h a) (g a)) :
    Commutes (mapCells (fun a => (homs a).f)) (Whole.execute side h) (Whole.execute side g) := by
  intro c r
  let f := fun a => (homs a).f
  have split := split_hom side h g homs (Partition.initial side c) r
  change interact (sessionEndpoints side g) (fun root => side root.target)
    (Partition.initial side (mapCells f c)) r = _ at split
  rw [← join_interact side g, split, Partition.partial_partition]
  simp only [Part.map_map]
  apply congrArg (fun k => Part.map k (Whole.execute side h c r))
  funext out
  cases out with
  | error => rfl
  | ok pair => rcases pair with ⟨t, final⟩; rfl

/-- Each actor may use its own common comparison coalgebra. In particular, an
unchanged peer can use its identity map to retain its concrete final cell. -/
theorem whole_common_image {U : A → Type} [DecidableEq A] (side : A → Bool)
    (h : Handlers A M O E S) (g : Handlers A M O E T) (k : Handlers A M O E U)
    (left : (a : A) → Mealy.Hom (h a) (k a)) (right : (a : A) → Mealy.Hom (g a) (k a))
    {c : Whole.Cells S} {d : Whole.Cells T}
    (same : ∀ a, (left a).f (c a) = (right a).f (d a)) (r : Request A M) :
    Part.map (mapState (mapCells (fun a => (left a).f))) (Whole.execute side h c r) =
      Part.map (mapState (mapCells (fun a => (right a).f))) (Whole.execute side g d r) :=
  Commutes.eq_of_common_image (whole_hom side h k left) (whole_hom side g k right) (funext same) r

/-- The same family of maps commutes with closing all actors by saturation. -/
theorem close_hom [DecidableEq A] (h : Handlers A M O E S) (g : Handlers A M O E T)
    (homs : (a : A) → Mealy.Hom (h a) (g a)) :
    Commutes (mapCells (fun a => (homs a).f)) (close h) (close g) := by
  intro c r
  let side := fun _ : A => false
  rw [close_eq_whole side g, close_eq_whole side h, whole_hom side h g homs, Part.map_map, Part.map_map]
  apply congrArg (fun k => Part.map k (Whole.execute side h c r))
  funext out
  cases out with
  | error => rfl
  | ok pair => rcases pair with ⟨t, final⟩; rfl

end LEE.Component
