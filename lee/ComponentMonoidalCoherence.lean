import ComponentMonoidal
import ComponentRoutingObservation

/-! Unit and associativity coherence for open, disjoint actor regions. The
input packets, errors, and marks have the same types throughout. State maps
reindex the typed cells and pending continuations; they do not merge locations.
-/
set_option autoImplicit false
namespace LEE.Component
namespace Monoidal
open RoutedLEE Routing

variable {I O E X Y Z : Type}
private theorem comp_state (f : X → Y) (g : Y → Z) :
    mapState (O := O) (E := E) g ∘ mapState f = mapState (g ∘ f) := by
  funext out; cases out <;> rfl

private theorem comp {f : X → Y} {g : Y → Z} {a : Open I O E X} {b : Open I O E Y}
    {c : Open I O E Z} (ab : Commutes f a b) (bc : Commutes g b c) : Commutes (g ∘ f) a c := by
  intro s i
  rw [Function.comp_apply,bc,ab,Part.map_map,comp_state]

/-- Reindex both local states before or after joining. Matching ownership on
each component ensures the same side receives each admitted packet. -/
theorem join_commutes {T T' U U' : Type} {a : Network I O E T} {a' : Network I O E T'}
    {b : Network I O E U} {b' : Network I O E U'} {f : T → T'} {g : U → U'}
    (la : a'.owns = a.owns) (lb : b'.owns = b.owns) (ha : Commutes f a.run a'.run)
    (hb : Commutes g b.run b'.run) : Commutes (Prod.map f g) (a.join b).run (a'.join b').run := by
  change Commutes _ (drive _ _) (drive _ _)
  have owns : (a'.dispatch b').owns = (a.dispatch b).owns := by funext i; simp [Network.dispatch,la,lb]
  rw [owns]
  apply drive_hom
  rintro ⟨s,t⟩ i
  cases left : a.owns i <;> cases right : b.owns i <;>
    simp [Network.dispatch,la,lb,left,right,Prod.map,ha s i,hb t i,Part.map_map,comp_state] <;> rfl

variable {K A M : Type} {S : A → Type} [DecidableEq K] [DecidableEq A]

abbrev empty (_ : K) : Bool := false
def noStates (place : A → K) : GroupState place empty M S := fun k => nomatch k.property
def noActors (place : A → K) : Family place empty M O E S := fun k => nomatch k.property

omit [DecidableEq A] in
theorem unique_empty (place : A → K) (s : GroupState place empty M S) :
    s = noStates place := by funext k; cases k.property

/-- The unitor has an actual inverse: the empty region has exactly one state,
even if the surrounding actor family has nontrivial private state. -/
def leftUnitor (place : A → K) (r : K → Bool) :
    GroupState place empty M S × GroupState place r M S ≃ GroupState place r M S where
  toFun := Prod.snd
  invFun s := (noStates place,s)
  left_inv p := by obtain ⟨s,t⟩ := p; simp [unique_empty place s]
  right_inv _ := rfl

def rightUnitor (place : A → K) (r : K → Bool) :
    GroupState place r M S × GroupState place empty M S ≃ GroupState place r M S where
  toFun := Prod.fst
  invFun s := (s,noStates place)
  left_inv p := by obtain ⟨s,t⟩ := p; simp [unique_empty place t]
  right_inv _ := rfl

/-- Joining the empty actor family on the left preserves every partial open
result, including external pass-through, under the left state unitor. -/
theorem left_unit (place : A → K) (r : K → Bool) (h : Family place r M O E S) :
    Commutes (leftUnitor (M := M) (S := S) place r).symm (group place r h).run
      ((group place empty (noActors place)).join (group place r h)).run := by
  let a := familyStep place r h
  let z := familyStep place empty (noActors (M := M) (O := O) (E := E) (S := S) place)
  change Commutes (fun s => (noStates place,s)) a.stabilize.run (z.stabilize.join a.stabilize).run
  rw [Network.join_stabilize z a (fun _ _ => rfl)]
  change Commutes _ (drive a.owns a.run) (drive (z.dispatch a).owns (z.dispatch a).run)
  have eq : (z.dispatch a).owns = a.owns := by funext p; rfl
  rw [eq]
  apply drive_hom
  intro s pkt
  cases owns : r pkt.1 <;> simp [Network.dispatch,z,a,familyStep,owns,Part.map_map,comp_state]
  rfl

theorem right_unit (place : A → K) (r : K → Bool) (h : Family place r M O E S) :
    Commutes (rightUnitor (M := M) (S := S) place r).symm (group place r h).run
      ((group place r h).join (group place empty (noActors place))).run := by
  let a := familyStep place r h
  let z := familyStep place empty (noActors (M := M) (O := O) (E := E) (S := S) place)
  change Commutes (fun s => (s,noStates place)) a.stabilize.run (a.stabilize.join z.stabilize).run
  rw [Network.join_stabilize a z (fun _ impossible => by cases impossible)]
  change Commutes _ (drive a.owns a.run) (drive (a.dispatch z).owns (a.dispatch z).run)
  have eq : (a.dispatch z).owns = a.owns := by funext p; simp [a,z,Network.dispatch,familyStep]
  rw [eq]
  apply drive_hom
  intro s pkt
  cases owns : r pkt.1 <;> simp [Network.dispatch,z,a,familyStep,owns,Part.map_map,comp_state]
  rfl

omit [DecidableEq A] in
/-- Both paths around the unit triangle drop the same empty family and keep
the same two local states, including their pending frames. -/
theorem unit_triangle (place : A → K) (a b : K → Bool) :
    (Prod.map ((rightUnitor (M := M) (S := S) place a) : _ → _) id) =
      Prod.map id ((leftUnitor (M := M) (S := S) place b) : _ → _) ∘
        (Equiv.prodAssoc (GroupState place a M S) (GroupState place empty M S)
          (GroupState place b M S) : _ → _) := rfl

variable {a b c : K → Bool}

def rebracket {V : K → Type} (x : (k : Location (union (union a b) c)) → V k.val) :
    (k : Location (union a (union b c))) → V k.val := fun k =>
  x ⟨k.val, by simpa [union,Bool.or_assoc] using k.property⟩

def splitLeft {V : K → Type} (x : (k : Location (union (union a b) c)) → V k.val) :
    (((k : Location a) → V k.val) × ((k : Location b) → V k.val)) × ((k : Location c) → V k.val) :=
  ((restrict (l := a) (r := b) (V := V) (restrict (V := V) x).1), (restrict (V := V) x).2)

def splitRight {V : K → Type} (x : (k : Location (union a (union b c))) → V k.val) :
    ((k : Location a) → V k.val) × (((k : Location b) → V k.val) × ((k : Location c) → V k.val)) :=
  ((restrict (V := V) x).1, restrict (l := b) (r := c) (V := V) (restrict (V := V) x).2)

omit [DecidableEq K] in
/-- The two ways of splitting the union state coincide after the product
associator; proof witnesses for region membership are irrelevant. -/
theorem restriction_assoc {V : K → Type} (s : (k : Location (union (union a b) c)) → V k.val) :
    Equiv.prodAssoc _ _ _ (splitLeft (V := V) s) =
      splitRight (V := V) (rebracket (a := a) (b := b) (c := c) (V := V) s) := rfl

omit [DecidableEq A] in
/-- Reassociating the ownership witnesses also preserves the handler actually
selected at every actor in the direct (ungrouped) family. -/
theorem family_assoc (place : A → K) (fa : Family place a M O E S)
    (fb : Family place b M O E S) (fc : Family place c M O E S) :
    rebracket (a := a) (b := b) (c := c)
      (V := fun k => SideHandlers (member place k) true M O E S)
      (unionFamily place (unionFamily place fa fb) fc) = unionFamily place fa (unionFamily place fb fc) := by
  funext k
  by_cases ha : a k.val = true <;> by_cases hb : b k.val = true <;>
    simp [rebracket,unionFamily,combine,union,ha,hb]

private theorem identity {V : Type} {p : Node I O E V} : Commutes id p p := by
  intro s i
  change p s i = Part.map _ (p s i)
  symm
  apply Part.map_id'
  intro out; cases out <;> rfl

/-- The partial run of the direct union agrees with both independently
grouped runs. The two state maps are independently defined via restriction to
the left- and right-associated ownership predicates. Outputs include the full
marked chronology, external packet, and every saved caller and cell. -/
theorem union_coherent (place : A → K)
    (fa : Family place a M O E S) (fb : Family place b M O E S) (fc : Family place c M O E S)
    (ab : ∀ k, b k = true → a k = false) (ac : ∀ k, c k = true → a k = false)
    (bc : ∀ k, c k = true → b k = false) :
    let both := unionFamily place fa fb
    let all := group place (union (union a b) c) (unionFamily place both fc)
    let p := group place a fa
    let q := group place b fb
    let r := group place c fc
    let V := fun k => RoutedLEE.State place k M S
    Commutes (splitLeft (V := V)) all.run ((p.join q).join r).run ∧
      Commutes (fun s => splitRight (V := V) (rebracket (a := a) (b := b) (c := c) (V := V) s))
        all.run (p.join (q.join r)).run := by
  dsimp only
  let p := group place a fa
  let q := group place b fb
  let r := group place c fc
  let abGroup := group place (union a b) (unionFamily place fa fb)
  let V := fun k => RoutedLEE.State place k M S
  have ab_c k (hk : c k = true) : union a b k = false := by simp [union,ac k hk,bc k hk]
  have inner := union_group place fa fb ab
  have outer := union_group place (unionFamily place fa fb) fc ab_c
  have lift : Commutes (Prod.map (restrict (l := a) (r := b) (V := V)) id)
      (abGroup.join r).run ((p.join q).join r).run :=
    join_commutes rfl rfl inner identity
  have leftRun := comp outer lift
  refine ⟨leftRun,?_⟩
  have apart (pkt : Packet K A M) (owns : (q.owns pkt || r.owns pkt) = true) : p.owns pkt = false := by
    rcases Bool.or_eq_true_iff.mp owns with hb | hc
    · exact ab pkt.1 hb
    · exact ac pkt.1 hc
  exact comp leftRun (Network.join_assoc p q r apart)

/-- Any pointwise mark observer, including a chosen cut or a relabeling of
locations, can be applied directly to both sides of a state correspondence. -/
theorem observed_commutes {I O E T U R : Type} {p : Node I O E T} {q : Node I O E U} {f : T → U}
    (law : Commutes f p q) (mark : O → Option R) :
    Commutes f (filterEvents mark p) (filterEvents mark q) := by
  intro s i
  rw [filterEvents,law s i,filterEvents,Part.map_map,Part.map_map,Network.filter_mapState]

/-- Keep the directed port of every edge crossing between distinct labels.
The label space may have any cardinality; only equality of labels is used.
The packet routing address and stored caller addresses remain in `K`. -/
def across {K L A M O : Type} [DecidableEq L] (label : K → L) :
    Mark K A M O → Option (L × L × Port (Delivery A M))
  | .activation .. => none
  | .crossing src dst p => if label src = label dst then none else some (label src,label dst,p)

/-- At the established Boolean cut the destination is redundant. Dropping it
recovers the exact previously defined binary wire on every finite mark list. -/
theorem bool_cut_wire {K A M O : Type} (cut : K → Bool) (marks : List (Mark K A M O)) :
    (marks.filterMap (across cut)).map (fun edge => (edge.1,edge.2.2)) = cutWire cut marks := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    cases m with
    | activation d v => simpa [cutWire,cutPort,across] using ih
    | crossing src dst p =>
      by_cases same : cut src = cut dst
      · simpa [cutWire,cutPort,across,same] using ih
      · simpa [cutWire,cutPort,across,same] using congrArg ((cut src,p) :: ·) ih

/-- The direct union's observable multiway boundary agrees with applying the
same observer independently inside each joined family. -/
theorem observed_union {L : Type} [DecidableEq L] (label : K → L) (place : A → K)
    (fa : Family place a M O E S) (fb : Family place b M O E S) (ab : ∀ k, b k = true → a k = false) :
    Commutes (stateEquiv (V := fun k => RoutedLEE.State place k M S) ab)
      (filterEvents (across label) (group place (union a b) (unionFamily place fa fb)).run)
      (((group place a fa).observe (across label)).join ((group place b fb).observe (across label))).run := by
  rw [← Network.observe_join]
  exact observed_commutes (union_group place fa fb ab) _

section Overlap
private def receiver (n : Nat) : Network Bool Nat Unit Unit :=
  ⟨id, fun _ _ => Part.some (.ok (⟨[n],none⟩,()))⟩
private def relay : Network Bool Nat Unit Unit :=
  ⟨Bool.not, fun _ _ => Part.some (.ok (⟨[],some true⟩,()))⟩

/-- Two receivers both own address `true`. The relay owns only `false`.
Sending to the relay selects a different receiver according to which group
can keep its emitted packet internal. Thus unrestricted network join does
not satisfy the product-associator equality. -/
theorem overlapping_receivers :
    ((receiver 1).join relay |>.join (receiver 3)).run (((),()),()) false =
      Part.some (.ok (⟨[1],none⟩,(((),()),()))) ∧
    ((receiver 1).join (relay.join (receiver 3))).run ((),((),())) false =
      Part.some (.ok (⟨[3],none⟩,((),((),())))) := by
  have innerL : .ok (⟨[1],none⟩,((),())) ∈ ((receiver 1).join relay).run ((),()) false := by
    apply mem_drive_iff.mpr
    exact Run.follow (s := ((),())) (i := false) (xs := []) (j := true) (u := ((),()))
      (Part.mem_some _) rfl (.finish (Part.mem_some _))
  have innerR : .ok (⟨[3],none⟩,((),())) ∈ (relay.join (receiver 3)).run ((),()) false := by
    apply mem_drive_iff.mpr
    exact Run.follow (s := ((),())) (i := false) (xs := []) (j := true) (u := ((),()))
      (Part.mem_some _) rfl (.finish (Part.mem_some _))
  constructor
  · exact Part.eq_some_iff.mpr (mem_drive_iff.mpr (.finish (Part.mem_map
      (mapState (fun s => (s,()))) innerL)))
  · exact Part.eq_some_iff.mpr (mem_drive_iff.mpr (.finish (Part.mem_map
      (mapState (fun s => ((),s))) innerR)))
end Overlap

end Monoidal
end LEE.Component
