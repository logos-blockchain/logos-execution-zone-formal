import FlatSplitCursor
import FlatSplitGuest

/-! Private prediction on the staged private actor cells alone. The local burst
invokes the hidden handlers up to the next crossing. The prediction driver
supplies the next callback or return itself from its saved rows. -/
set_option autoImplicit false
namespace LEE.V041.FlatSplit
open WorkStack FlatRefinement
open Component (Port Delivery Input Request Burst)

abbrev PrivateState := Component.SideState side false Nat (fun _ => Nat)
abbrev BoundaryPort := Port (Delivery Actor Nat)
abbrev LocalInput := Input (Request Actor Nat) BoundaryPort

abbrev privateEndpoint (h : Handler) :=
  Component.saturate (S := fun _ => Nat) (M := Nat) (O := Nat) (E := Unit)
    side false (fun a => program h a.val)

/-- A local turn uses only its private stack and private cells. Upon yielding to
public execution the driver opens the next prediction row. Each incoming callback
is chosen from that row before any private guest runs. An exhausted row resumes
the actual suspended caller. Both cursor components must finish empty. -/
inductive Prepare (h : Handler) : Option LocalInput → PrivateState → Cursor →
    List Token → List (List Event) → PrivateState → Prop where
  | idle {s} : Prepare h none s ⟨[], []⟩ [] [] s
  | finish {i s ev u} : GuestBurst h false s i ev none u →
      Prepare h (some i) s ⟨[], []⟩ [] [ev] u
  | outward {i s ev d n row gs outer w chunks u} :
      GuestBurst h false s i ev (some (.call (toDelivery (.pub d)))) n →
      Prepare h none n ⟨gs,row :: outer⟩ w chunks u →
      Prepare h (some i) s ⟨row :: gs,outer⟩ (.toPublic d :: w) (ev :: chunks) u
  | closePrivate {i s ev n q w chunks u} :
      GuestBurst h false s i ev (some .returned) n →
      Prepare h none n q w chunks u →
      Prepare h (some i) s q (.endPrivate :: w) (ev :: chunks) u
  | callback {s gs d row outer w chunks u} : FromPublic d →
      Prepare h (some (.incoming (.call (toDelivery (.priv d))))) s ⟨gs,row :: outer⟩ w chunks u →
      Prepare h none s ⟨gs,(d :: row) :: outer⟩ (.toPrivate d :: w) chunks u
  | closePublic {s gs outer w chunks u} :
      Prepare h (some (.incoming .returned)) s ⟨gs,outer⟩ w chunks u →
      Prepare h none s ⟨gs,[] :: outer⟩ (.endPublic :: w) chunks u

private theorem Prepare.project {h i s q w chunks u} (run : Prepare h i s q w chunks u) :
    Component.Plays false (privateEndpoint h) i s (ports w) chunks u ∧
    Walk q w ⟨[],[]⟩ := by
  induction run with
  | idle => exact ⟨.idle,.nil⟩
  | finish step => exact ⟨.finish (guestBurst_iff.mp step),.nil⟩
  | outward step _ ih => exact ⟨.send (guestBurst_iff.mp step) ih.1, .cons .outward ih.2⟩
  | closePrivate step _ ih => exact ⟨.send (guestBurst_iff.mp step) ih.1, .cons .closePrivate ih.2⟩
  | callback pub _ ih => exact ⟨.receive ih.1, .cons (.callback pub) ih.2⟩
  | closePublic _ ih => exact ⟨.receive ih.1, .cons .closePublic ih.2⟩

private theorem Prepare.lift {h i s q w chunks u}
    (play : Component.Plays false (privateEndpoint h) i s (ports w) chunks u)
    (cursor : Walk q w ⟨[],[]⟩) : Prepare h i s q w chunks u := by
  induction w generalizing i s q chunks with
  | nil => cases cursor; cases play with
           | idle => exact .idle
           | finish step => exact .finish (guestBurst_iff.mpr step)
  | cons tok w ih =>
    cases cursor with
    | cons advance tail =>
      cases advance with
      | outward =>
        cases play with | send step wait => exact .outward (guestBurst_iff.mpr step) (ih wait tail)
      | closePrivate =>
        cases play with | send step wait => exact .closePrivate (guestBurst_iff.mpr step) (ih wait tail)
      | callback pub => cases play with | receive next => exact .callback pub (ih next tail)
      | closePublic => cases play with | receive next => exact .closePublic (ih next tail)

def PrivatePart (h : Handler) (receiver message : Nat) (s : Side)
    (groups : List (List Call)) (w : List Token) (u : Side) : Prop :=
  ∃ chunks, Prepare h (some (.start (request receiver message))) (localState false s)
      ⟨groups, []⟩ w chunks (localState false u) ∧
    u.inputs = s.inputs ++ chunks.flatten.map logEntry

/-- Private prediction consults only private handlers and cells. The group
condition depends only on the supplied predictions and boundary word. -/
theorem private_iff_play {h r m s gs w u} :
    PrivatePart h r m s gs w u ↔
      (∃ chunks, Component.Plays false (privateEndpoint h) (some (.start (request r m)))
        (localState false s) (ports w) chunks (localState false u) ∧
        u.inputs = s.inputs ++ chunks.flatten.map logEntry) ∧ Consumes gs w := by
  constructor
  · rintro ⟨chunks,run,log⟩
    exact ⟨⟨chunks,run.project.1,log⟩,run.project.2⟩
  · rintro ⟨⟨chunks,play,log⟩,cursor⟩
    exact ⟨chunks,Prepare.lift play cursor,log⟩

theorem private_iff_sideAccepts {h r m s gs w u} :
    PrivatePart h r m s gs w u ↔ SideAccepts h false (some (request r m)) s w u ∧ Consumes gs w :=
  private_iff_play

private theorem same_burst {h b s i ev p u xs q v} (left : GuestBurst h b s i ev p u)
    (right : GuestBurst h b s i xs q v) : ev = xs ∧ p = q ∧ u = v := by
  cases Part.mem_unique (guestBurst_iff.mp left) (guestBurst_iff.mp right)
  exact ⟨rfl,rfl,rfl⟩

private theorem same_call {d e : Call} (eq : toDelivery (.pub d) = toDelivery (.pub e)) : d = e := by
  have tagged : encode (.toPublic d) = encode (.toPublic e) := congrArg (fun delivery =>
    (false, Component.Port.call delivery)) eq
  exact Token.toPublic.inj (encode_injective tagged)

private theorem Prepare.unique {h i s q w chunks u} (run : Prepare h i s q w chunks u) :
    ∀ {v xs t}, Prepare h i s q v xs t → w = v ∧ chunks = xs ∧ u = t := by
  induction run with
  | idle => intro v xs t other; cases other; exact ⟨rfl,rfl,rfl⟩
  | finish fired =>
    intro v xs t other
    cases other with
    | finish g => obtain ⟨rfl,_,rfl⟩ := same_burst fired g; exact ⟨rfl,rfl,rfl⟩
    | closePrivate g _ => cases (same_burst fired g).2.1
  | outward fired _ ih =>
    intro v xs t other
    cases other with
    | outward g next =>
      obtain ⟨rfl,port,rfl⟩ := same_burst fired g
      cases same_call (Component.Port.call.inj (Option.some.inj port))
      obtain ⟨rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl⟩
    | closePrivate g _ => cases (same_burst fired g).2.1
  | closePrivate fired _ ih =>
    intro v xs t other
    cases other with
    | finish g => cases (same_burst fired g).2.1
    | outward g _ => cases (same_burst fired g).2.1
    | closePrivate g next =>
      obtain ⟨rfl,_,rfl⟩ := same_burst fired g
      obtain ⟨rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl⟩
  | callback pub _ ih =>
    intro v xs t other
    cases other with
    | callback _ next =>
      obtain ⟨rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl⟩
  | closePublic _ ih =>
    intro v xs t other
    cases other with
    | closePublic next =>
      obtain ⟨rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl⟩

/-- Fixed predictions and starting private cells determine the entire generated
word and the complete private successor, without any choice of a public play. -/
theorem PrivatePart.unique {h r m s gs w u v t} (a : PrivatePart h r m s gs w u)
    (b : PrivatePart h r m s gs v t) : w = v ∧ u = t := by
  obtain ⟨_,ra,alog⟩ := a
  obtain ⟨_,rb,blog⟩ := b
  obtain ⟨rfl,rfl,state⟩ := ra.unique rb
  have cells : u.state = t.state := funext fun n =>
    congrArg (fun x : PrivateState => x.cells ⟨.hidden n,rfl⟩) state
  have logs := alog.trans blog.symm
  refine ⟨rfl, ?_⟩
  cases u; cases t; cases cells; cases logs; rfl

end LEE.V041.FlatSplit
