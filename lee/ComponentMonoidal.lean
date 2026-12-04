import ComponentGrouping
import ComponentRoutedLEE

/-! Disjoint routed actor regions as open components. A region owns exactly its
locations. Its state is the dependent product of their actor cells, saved work
and return stacks. A packet for any other location remains outward-facing.
-/
set_option autoImplicit false
namespace LEE.Component.Routing.Network

/-- Maximal local routing within a network's own address domain. -/
def stabilize {I O E S : Type} (a : Network I O E S) : Network I O E S :=
  ⟨a.owns,drive a.owns a.run⟩

/-- Following both disjoint networks independently to their first outward
packet and then joining is the same as directly driving their single-step
dispatch over the union. Includes outward packets and undefined executions. -/
theorem join_stabilize {I O E S T : Type} (a : Network I O E S) (b : Network I O E T)
    (disjoint : ∀ i, b.owns i = true → a.owns i = false) :
    (a.stabilize.join b.stabilize).run = (a.join b).run := by
  let d := a.dispatch b
  let inner (i j : I) := if a.owns i then a.owns j else if b.owns i then b.owns j else false
  have localEq : (a.stabilize.dispatch b.stabilize).run = fun st i => drive (inner i) d.run st i := by
    funext st i
    by_cases left : a.owns i = true
    · have law (s : S) (j : I) (own : a.owns j = true) :
          d.run (s,st.2) j = Part.map (mapState (fun t => (t,st.2))) (a.run s j) := by
        simp [d,dispatch,own]
      have same := drive_hom_on a.owns a.run d.run (fun t => (t,st.2)) law st.1 i left
      simpa [stabilize,dispatch,inner,left] using same.symm
    · by_cases right : b.owns i = true
      · have law (s : T) (j : I) (own : b.owns j = true) :
            d.run (st.1,s) j = Part.map (mapState (fun t => (st.1,t))) (b.run s j) := by
          simp [d,dispatch,own,disjoint j own]
        have same := drive_hom_on b.owns b.run d.run (fun t => (st.1,t)) law st.2 i right
        simpa [stabilize,dispatch,inner,left,right] using same.symm
      · simpa [stabilize,dispatch,inner,left,right,d] using
          (congrFun (congrFun (drive_never d.run) st) i).symm
  change drive d.owns (a.stabilize.dispatch b.stabilize).run = drive d.owns d.run
  rw [localEq]
  apply drive_staged
  intro i j stay
  by_cases ha : a.owns i = true
  · simp [inner,ha] at stay
    simp [d,dispatch,stay]
  · by_cases hb : b.owns i = true <;> simp [inner,ha,hb] at stay
    simp [d,dispatch,stay]

end LEE.Component.Routing.Network

namespace LEE.Component.Monoidal
open RoutedLEE Routing
variable {K A M O E : Type} {S : A → Type} [DecidableEq K] [DecidableEq A]
abbrev Location (region : K → Bool) := {k : K // region k = true}
abbrev GroupState (place : A → K) (region : K → Bool) (M : Type) (S : A → Type) :=
  ∀ k : Location region, RoutedLEE.State place k.val M S
abbrev Family (place : A → K) (region : K → Bool) (M O E : Type) (S : A → Type) :=
  ∀ k : Location region, SideHandlers (member place k.val) true M O E S

/-- Direct independently allocated family dispatch. No handler or cell for a
third location is supplied to this construction. -/
def familyStep (place : A → K) (region : K → Bool) (h : Family place region M O E S) :
    Network (Packet K A M) (Mark K A M O) (Failure E) (GroupState place region M S) where
  owns pkt := region pkt.1
  run s pkt :=
    if inside : region pkt.1 = true then
      let k : Location region := ⟨pkt.1,inside⟩
      Part.map (mapState (Function.update s k)) (leafLocal place k.val (h k) (s k) pkt)
    else Part.some (.ok (⟨[],some pkt⟩,s))

/-- Saturate a given family over its owned locations, leaving a packet for an
outsider unconsumed. Each location saturates its own actor handlers. -/
def group (place : A → K) (region : K → Bool) (h : Family place region M O E S) :=
  (familyStep place region h).stabilize

def union (left right : K → Bool) (k : K) := left k || right k

def inLeft {l r : K → Bool} (k : Location l) : Location (union l r) := ⟨k.val,by simp [union,k.property]⟩
def inRight {l r : K → Bool} (k : Location r) : Location (union l r) := ⟨k.val,by simp [union,k.property]⟩

def restrict {V : K → Type} {l r : K → Bool} (s : (k : Location (union l r)) → V k.val) :
    ((k : Location l) → V k.val) × ((k : Location r) → V k.val) :=
  (fun k => s (inLeft k), fun k => s (inRight k))

/-- Form the union by ordinary dependent case analysis on the location. -/
def combine {V : K → Type} {l r : K → Bool}
    (left : (k : Location l) → V k.val) (right : (k : Location r) → V k.val)
    (k : Location (union l r)) : V k.val :=
  if inside : l k.val = true then left ⟨k.val,inside⟩
  else right ⟨k.val,by have := k.property; simpa [union,inside] using this⟩

variable {l r : K → Bool}

def stateEquiv {V : K → Type} (disjoint : ∀ k, r k = true → l k = false) :
    ((k : Location (union l r)) → V k.val) ≃
      (((k : Location l) → V k.val) × ((k : Location r) → V k.val)) where
  toFun := restrict
  invFun s := combine s.1 s.2
  left_inv s := by funext k; dsimp only [combine]; split <;> rfl
  right_inv s := by
    apply Prod.ext
    · funext k; simp [restrict,combine,inLeft,k.property]
    · funext k; simp [restrict,combine,inRight,disjoint k.val k.property]

private theorem restrict_left {V : K → Type} (disjoint : ∀ k, r k = true → l k = false)
    (s : (k : Location (union l r)) → V k.val) (k : Location l) (v : V k.val) :
    restrict (Function.update s (inLeft k) v) = (Function.update (restrict s).1 k v,(restrict s).2) := by
  apply Prod.ext
  · funext j
    by_cases same : j = k
    · subst j; simp [restrict]
    · have apart : inLeft (r := r) j ≠ inLeft k := fun eq => same (Subtype.ext (congrArg (fun x : Location (union l r) => x.val) eq))
      simp [restrict,Function.update_of_ne apart,Function.update_of_ne same]
  · funext j
    have apart : inRight (l := l) j ≠ inLeft k := by
      intro eq
      have bad : l j.val = true := (congrArg (fun x : Location (union l r) => l x.val) eq).trans k.property
      simp [disjoint j.val j.property] at bad
    simp [restrict,Function.update_of_ne apart]

private theorem restrict_right {V : K → Type} (disjoint : ∀ k, r k = true → l k = false)
    (s : (k : Location (union l r)) → V k.val) (k : Location r) (v : V k.val) :
    restrict (Function.update s (inRight k) v) = ((restrict s).1, Function.update (restrict s).2 k v) := by
  apply Prod.ext
  · funext j
    have apart : inLeft (r := r) j ≠ inRight k := by
      intro eq
      have bad : l k.val = true := (congrArg (fun x : Location (union l r) => l x.val) eq).symm.trans j.property
      simp [disjoint k.val k.property] at bad
    simp [restrict,Function.update_of_ne apart]
  · funext j
    by_cases same : j = k
    · subst j; simp [restrict]
    · have apart : inRight (l := l) j ≠ inRight k := fun eq => same (Subtype.ext (congrArg (fun x : Location (union l r) => x.val) eq))
      simp [restrict,Function.update_of_ne apart,Function.update_of_ne same]

def unionFamily (place : A → K) (left : Family place l M O E S) (right : Family place r M O E S) :
    Family place (union l r) M O E S :=
  combine (l := l) (r := r) (V := fun k => SideHandlers (member place k) true M O E S) left right

private theorem union_dispatch (place : A → K) (left : Family place l M O E S)
    (right : Family place r M O E S) (disjoint : ∀ k, r k = true → l k = false) :
    Commutes (restrict (V := fun k => RoutedLEE.State place k M S))
      (familyStep place (union l r) (unionFamily place left right)).run
      ((familyStep place l left).dispatch (familyStep place r right)).run := by
  intro s pkt
  obtain ⟨k,i⟩ := pkt
  by_cases onLeft : l k = true
  · simp only [Network.dispatch,familyStep,union,onLeft,if_true,Bool.true_or,dif_pos,
      unionFamily,combine,Part.map_map]
    apply congrArg (fun f => Part.map f (leafLocal place k (left ⟨k,onLeft⟩) (s (inLeft ⟨k,onLeft⟩)) (k,i)))
    funext out
    cases out with
    | error => rfl
    | ok p =>
      obtain ⟨b,v⟩ := p
      exact congrArg (fun z => Except.ok (b,z)) (restrict_left (V := fun k => RoutedLEE.State place k M S) disjoint s ⟨k,onLeft⟩ v).symm
  · by_cases onRight : r k = true
    · simp only [Network.dispatch,familyStep,union,onLeft,onRight,if_false,if_true,Bool.or_true,
        dif_neg,dif_pos,unionFamily,combine,Part.map_map]
      apply congrArg (fun f => Part.map f (leafLocal place k (right ⟨k,onRight⟩) (s (inRight ⟨k,onRight⟩)) (k,i)))
      funext out
      cases out with
      | error => rfl
      | ok p =>
        obtain ⟨b,v⟩ := p
        exact congrArg (fun z => Except.ok (b,z)) (restrict_right (V := fun k => RoutedLEE.State place k M S) disjoint s ⟨k,onRight⟩ v).symm
    · have outside : union l r k = false := by simp [union,onLeft,onRight]
      simp [Network.dispatch,familyStep,outside,onLeft,onRight,mapState]
      rfl

/-- The state equivalence splits only by the two given ownership predicates.
The left side dispatches directly in an independently combined family; the
right side joins two already-saturated autonomous regions. A successful
outward packet, the full marked activation/crossing sequence, both collections
of stacks and cells, and all partial failures agree for every open input. -/
theorem union_group (place : A → K) (left : Family place l M O E S) (right : Family place r M O E S)
    (disjoint : ∀ k, r k = true → l k = false) :
    Commutes (stateEquiv (V := fun k => RoutedLEE.State place k M S) disjoint)
      (group place (union l r) (unionFamily place left right)).run
      ((group place l left).join (group place r right)).run := by
  let a := familyStep place l left
  let b := familyStep place r right
  have apart (p : Packet K A M) (hp : b.owns p = true) : a.owns p = false := disjoint p.1 hp
  change Commutes (restrict (l := l) (r := r) (V := fun k => RoutedLEE.State place k M S)) (drive (fun p : Packet K A M => union l r p.1)
    (familyStep place (union l r) (unionFamily place left right)).run) (a.stabilize.join b.stabilize).run
  rw [Network.join_stabilize a b apart]
  exact drive_hom _ _ _ _ (union_dispatch place left right disjoint)

/-- The group cannot yield a packet destined for one of its own locations.
This is a property of every finite drive result; it imposes no conditions on
how the initial packet entered or what local continuations are saved. -/
theorem outward_only (place : A → K) (region : K → Bool) (h : Family place region M O E S)
    {s input marks pkt final}
    (mem : .ok (⟨marks,some pkt⟩,final) ∈ (group place region h).run s input) :
    region pkt.1 = false := by
  have run := mem_drive_iff.mp mem
  generalize eq : (Except.ok (⟨marks,some pkt⟩,final) : Routing.Result _ _ (Failure E) _) = out at run
  clear mem
  induction run generalizing marks with
  | reject => cases eq
  | finish => cases eq
  | leave _ outside => cases eq; exact outside
  | @follow s i xs j u out step inside tail ih =>
    cases out with
    | error => cases eq
    | ok pair =>
      obtain ⟨⟨ys,next⟩,v⟩ := pair
      cases eq
      exact ih rfl

/-- A packet already outside the region passes through unchanged and consumes
no handler or local state. -/
theorem external_input (place : A → K) (region : K → Bool) (h : Family place region M O E S)
    (s : GroupState place region M S) (pkt : Packet K A M) (outside : region pkt.1 = false) :
    (group place region h).run s pkt = Part.some (.ok (⟨[],some pkt⟩,s)) := by
  apply Part.eq_some_iff.mpr
  apply mem_drive_iff.mpr
  apply Routing.Run.leave (j := pkt)
  · simp [familyStep,outside]
  · exact outside

/-- The empty family has no owned location. Every packet passes through without
producing marks, including a root or return aimed at a third participant. -/
theorem empty_run (place : A → K) (h : Family place (fun _ => false) M O E S) (s pkt) :
    (group place (fun _ => false) h).run s pkt = Part.some (.ok (⟨[],some pkt⟩,s)) :=
  external_input place _ h s pkt rfl

end LEE.Component.Monoidal
