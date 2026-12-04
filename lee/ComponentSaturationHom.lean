import ComponentSaturation
import ComponentMorphism
import MealyHom

/-! # Lifting state representations through dispatch and saturation

An addressed family may be partial. Transport keeps every pending task,
observed activation and boundary port, while mapping the cell state. No inverse
or injectivity of the state map is needed.
-/
set_option autoImplicit false
namespace LEE.Component

variable {A M O E : Type} {S T : A → Type}

def SideState.mapCells {side : A → Bool} {b : Bool}
    (φ : SideCells side b S → SideCells side b T) (q : SideState side b M S) :
    SideState side b M T := ⟨q.stack, φ q.cells⟩

def mapSideCells (side : A → Bool) (b : Bool) (f : (a : A) → S a → T a) :
    SideCells side b S → SideCells side b T := mapCells (fun a => f a.val)

def mapSideState (side : A → Bool) (b : Bool) (f : (a : A) → S a → T a) :
    SideState side b M S → SideState side b M T := SideState.mapCells (mapSideCells side b f)

private theorem accept_map (side : A → Bool) (b : Bool) (φ : SideCells side b S → SideCells side b T)
    (q : SideState side b M S) (i : Input (Request A M) (Port (Delivery A M))) :
    acceptInput (E := E) side b (q.mapCells φ) i =
      (acceptInput side b q i).map (SideState.mapCells φ) := by
  obtain ⟨stack, c⟩ := q
  cases i with
  | start r => simp only [acceptInput, SideState.mapCells]; split <;> rfl
  | incoming port =>
    cases port with
    | call d => simp only [acceptInput, SideState.mapCells]; split <;> rfl
    | returned =>
      cases stack with
      | nil => rfl
      | cons t rest => cases t <;> rfl

private def mapCursor {side : A → Bool} {b : Bool} (φ : SideCells side b S → SideCells side b T)
    (cursor : List (Delivery A M × O) × SideState side b M S) :=
  (cursor.1, cursor.2.mapCells φ)

private theorem step_commutes (side : A → Bool) (b : Bool)
    (φ : SideCells side b S → SideCells side b T) (p : AddressedFamily side b M O E S)
    (q : AddressedFamily side b M O E T) (law : Commutes φ p q) (cursor) :
    saturationStep side b q (mapCursor φ cursor) =
      Part.map (Sum.map (mapState (SideState.mapCells φ)) (mapCursor φ))
        (saturationStep side b p cursor) := by
  obtain ⟨xs, ⟨stack, c⟩⟩ := cursor
  cases stack with
  | nil => rfl
  | cons t rest =>
    cases t with
    | awaitReturn | sendReturn => rfl
    | issue d =>
      by_cases home : side d.target = b
      · simp only [saturationStep, mapCursor, SideState.mapCells, localTickOpen, if_pos home,
                   law c d, Part.map_map]
        apply congrArg (fun k => Part.map k (p c d))
        funext result
        cases result with
        | error => rfl
        | ok ans => obtain ⟨⟨event, children⟩, u⟩ := ans; rfl
      · simp [saturationStep, mapCursor, SideState.mapCells, localTickOpen, home]
        rfl

/-- Commutation of partial addressed families lifts to saturation. This is
pointwise equality in `Part`, including rejection and undefined inputs. -/
theorem saturateOpen_commutes (side : A → Bool) (b : Bool)
    (φ : SideCells side b S → SideCells side b T)
    (p : AddressedFamily side b M O E S) (q : AddressedFamily side b M O E T)
    (law : Commutes φ p q) :
    Commutes (SideState.mapCells φ) (saturateOpen side b p) (saturateOpen side b q) := by
  intro state i
  unfold saturateOpen
  rw [accept_map]
  cases prepared : acceptInput (E := E) side b state i with
  | error => rfl
  | ok active =>
    exact fix_commutes _ _ (mapCursor φ) (mapState (SideState.mapCells φ))
      (step_commutes side b φ p q law) ([], active)

/-- Dispatch with interpreter-stamped senders lifts actor coalgebra homomorphisms
to a state map on the entire addressed family on this side. -/
theorem family_hom [DecidableEq A] (side : A → Bool) (b : Bool)
    (h : Handlers A M O E S) (g : Handlers A M O E T)
    (homs : (a : A) → Mealy.Hom (h a) (g a)) :
    Commutes (mapSideCells side b (fun a => (homs a).f))
      (family side b (fun a => h a.val)) (family side b (fun a => g a.val)) := by
  intro c d
  by_cases home : side d.target = b
  · simp only [family, dif_pos home, embed, Mealy.bundle, Part.map_some]
    let actor : {a // side a = b} := ⟨d.target, home⟩
    have laws := Mealy.hom_step (homs d.target) (c actor) d
    change g d.target (mapSideCells side b (fun a => (homs a).f) c actor) d = _ at laws
    rw [laws]
    cases step : h d.target (c actor) d with
    | error => rfl
    | ok ans =>
      obtain ⟨r, v⟩ := ans
      simp [mapState, Except.map, mapSideCells, mapCells_update, actor]
  · simp [family, home, mapState, Except.map]

theorem saturate_hom [DecidableEq A] (side : A → Bool) (b : Bool)
    (h : Handlers A M O E S) (g : Handlers A M O E T)
    (homs : (a : A) → Mealy.Hom (h a) (g a)) :
    Commutes (mapSideState side b (fun a => (homs a).f))
      (saturate side b (fun a => h a.val)) (saturate side b (fun a => g a.val)) :=
  saturateOpen_commutes side b _ _ _ (family_hom side b h g homs)

end LEE.Component
