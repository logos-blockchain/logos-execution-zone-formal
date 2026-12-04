import ComponentResourceChecks

/-! One fixed public program exercised on successive admitted private-root
attempts. A refused public handler has already staged a large write. Only the
proof-funded branch credits the other public address. -/
set_option autoImplicit false
namespace LEE.Component.PublicLedger.Examples

inductive Fault where | guest | overflow deriving DecidableEq, Repr
private abbrev Actor := Option Bool
private abbrev Entry := Bool × Nat
private def side (a : Actor) := a.isSome
private def addresses : Bool ≃ {a // side a = true} where
  toFun b := ⟨some b,rfl⟩
  invFun a := a.val.getD false
  left_inv _ := rfl
  right_inv a := by obtain ⟨a,ok⟩ := a; cases a <;> first | rfl | cases ok

private def enc : Encoding side Bool Nat Nat Entry where
  addresses := addresses
  entry e := (e.1.target.getD false,e.2)
  target := Prod.fst
  addressed d _ home := by obtain ⟨_,target,_⟩ := d; cases target <;> first | rfl | cases home

private def h : SideHandlers side true Nat Nat Unit (fun _ => Nat) := fun _ n d =>
  if d.message = 2 then .error ()
  else if d.message = 1 then .ok (⟨n,[⟨d.target,2⟩]⟩,n+100)
  else .ok (⟨n,[]⟩,n+1)

private def delivery (n : Nat) : Delivery Actor Nat := ⟨some none,some false,n⟩
private def attempt (n : Nat) (funding : Funding Bool) (limit : Nat := 20) : Attempt Actor Nat Bool Fault Entry :=
  ⟨[(false,.call (delivery n)),(true,.returned)],
   ⟨none,none,fun _ => none,fun _ => none,none,none,funding,limit,.overflow⟩⟩

private def charged (_ : Fault) := true
private def reason (_ : WireAttempt.Diagnostic Actor Unit) := Fault.guest
private def seen (xs : List Entry) := xs.map Prod.snd
private def machine := wireMachine side h enc reason charged seen
private def next (s : Ledger Bool) := Function.update s false (s false + 1)

private theorem quiet_trial {F : Type} (explain : WireAttempt.Diagnostic Actor Unit → F) (s : Ledger Bool) :
    .ok ([(false,s false)],next s) ∈ endpoint side h enc.addresses explain enc.entry s (attempt 0 .absent).word := by
  let public := fun a : {a // side a = true} => s (addresses.symm a)
  let final := Function.update public ⟨some false,rfl⟩ (s false+1)
  have raw : .ok ([(delivery 0,s false)],final) ∈ WireAttempt.run side h public (attempt 0 .absent).word := by
    apply (WireAttempt.mem_run_iff ..).mpr
    repeat' first | exact WireAttempt.Run.stop rfl | apply WireAttempt.Run.next rfl
  have same : (fun k => final (addresses k)) = next s := by funext k; cases k <;> rfl
  apply (Part.mem_map_iff _).mpr
  exact ⟨_,raw,congrArg (fun f => Except.ok ([(false,s false)],f)) same⟩

private theorem quiet (s : Ledger Bool) :
    .ok (.main [s false],next s) ∈ machine s (attempt 0 .absent) := by
  have correct : mainCells enc.target s (next s) [(false,s false)] = next s := by funext k; cases k <;> rfl
  apply Part.mem_map
  change (Receipt.main [s false],next s) ∈ Part.map _ (endpoint side h enc.addresses reason enc.entry s _)
  have actual := Part.mem_map (finish charged enc.target seen s (attempt 0 .absent).controls) (quiet_trial reason s)
  change (Receipt.main [s false],mainCells enc.target s (next s) [(false,s false)]) ∈ _ at actual
  rwa [correct] at actual

private theorem refuses (s : Ledger Bool) (funding : Funding Bool) (limit : Nat) :
    .error Fault.guest ∈ endpoint side h enc.addresses reason enc.entry s (attempt 1 funding limit).word := by
  have raw : .error ⟨1,.handler (some false) ()⟩ ∈ WireAttempt.run side h
      (fun a => s (addresses.symm a)) (attempt 1 funding limit).word := by
    apply (WireAttempt.mem_run_iff ..).mpr
    repeat' first | exact WireAttempt.Run.stop rfl | apply WireAttempt.Run.next rfl
  exact Part.mem_map _ raw

private theorem failing (s : Ledger Bool) (f : Funding Bool) (limit : Nat) :
    .ok (onFailure charged s (attempt 1 f limit).controls .guest) ∈ machine s (attempt 1 f limit) := by
  apply Part.mem_map
  exact Part.mem_map (finish charged enc.target seen s (attempt 1 f limit).controls) (refuses s f limit)

private def genesis : Ledger Bool | false => 4 | true => 7
private def funded := attempt 1 (.proof true 3)
private def paid := credit (next genesis) true 3

/-- The second attempt stages a write of 105 to the first address and then
refuses. The proof fee credits 7→10 at the other address. The final successful
actor reads 5; neither an external fee nor an unfunded rejection writes it. -/
theorem four_branches :
    .ok ([.main [4],.proofFee .guest true 3,.externalFee .guest,.rejected .guest,.main [5]],next paid) ∈
      history machine genesis [attempt 0 .absent, funded,attempt 1 .external,attempt 1 .absent,attempt 0 .absent] ∧
      next paid false = 6 ∧ next paid true = 10 := by
  refine ⟨?_,rfl,rfl⟩
  apply history_cons.mpr
  refine ⟨_,_,_,quiet genesis,?_,rfl⟩
  apply history_cons.mpr
  refine ⟨_,_,_,failing (next genesis) (.proof true 3) 20,?_,rfl⟩
  apply history_cons.mpr
  refine ⟨_,_,_,failing paid .external 20,?_,rfl⟩
  apply history_cons.mpr
  refine ⟨_,_,_,failing paid .absent 20,?_,rfl⟩
  apply history_cons.mpr
  exact ⟨_,_,[],quiet paid,Part.mem_some _,rfl⟩

/-- The same offered word and fee at a lower capacity rejects the charge, so
both the staged guest write and the attempted credit disappear. -/
theorem capacity_rejection :
    .ok (.rejected .overflow,genesis) ∈ machine genesis (attempt 1 (.proof true 3) 9) :=
  failing genesis (.proof true 3) 9

namespace Resources
open ResourceLedger (State Journal)

private def errors : ResourceLedger.Checks.Errors Bool Nat Nat Nat :=
  ⟨fun nf => 100+nf,fun r => 200+r,300,fun _ => 400,fun _ => 500,fun _ => 600⟩

private abbrev L := State Bool Nat Nat Nat Bool
private def original : L := {data := genesis,leaves := [8],registered := [8],spent := [90],roots := [1]}
private def journal (log : List Entry) : Journal Bool Nat Nat Bool :=
  {notes := [31],publications := log.map (fun e => 77+e.2),nullifiers := [10],bindings := [(true,false)]}
private def gates (s : L) : Controls Bool Nat Entry :=
  {admission := none,feeFresh := none,
   support := fun log => ResourceLedger.Checks.support errors s (journal log).bindings (log.map (fun _ => some true)),
   mainCheck := fun log => ResourceLedger.Checks.preflight errors s [(10,1)] (journal log).bindings
     (log.map (fun _ => some true)),
   feeCheck := none,externalCheck := none,funding := .absent,limit := 20,overflow := 700}

private def run := ResourceLedger.wireMachine List.length side h enc (fun _ => 9) (fun _ => true) seen
  (fun _ : Unit => (attempt 0 .absent).word) (fun s _ => gates s) (fun _ => journal) (fun _ => {})
private def afterMain := ResourceLedger.commit List.length original
  (mainCells enc.target genesis (next genesis) [(false,4)]) (journal [(false,4)])

private theorem using_trial (s : L) :
    .ok (ResourceLedger.advance List.length seen journal {} s
      (finish (fun _ => true) enc.target id s.data (gates s) (.ok ([(false,s.data false)],next s.data)))) ∈
        run s () := by
  apply Part.mem_map
  apply Part.mem_map
  exact Part.mem_map (finish (fun _ => true) enc.target id s.data (gates s)) (quiet_trial (fun _ => 9) s.data)

/-- The very same input runs the public guest twice. The first receipt commits
a public publication derived from its actual pre-state 4. The second attempt
meets both an already-spent nullifier and an already-registered binding; the
spent-nullifier error takes priority and the tentative second write disappears. -/
theorem same_input_new_resources :
    .ok ([.main [4],.rejected 110],afterMain) ∈ history run original [(),()] ∧
      afterMain.data false = 5 ∧ afterMain.data true = 7 ∧ afterMain.leaves = [8,31,81] ∧
      afterMain.registered = [31,8] ∧ afterMain.spent = [10,90] ∧ afterMain.roots = [3,1] ∧
      afterMain.bindings true = some false := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  apply history_cons.mpr
  refine ⟨_,_,_,using_trial original,?_,rfl⟩
  apply history_cons.mpr
  exact ⟨_,_,[],using_trial afterMain,Part.mem_some _,rfl⟩

/-- An external revert can be the first successful root registration even
with no notes, fee transfer, or publications. Rejection at that head cannot
register its root. -/
theorem external_registers_empty_effect :
    let s := {original with roots := []}
    let e := ResourceLedger.advance List.length seen journal {} s (.externalFee (9 : Nat),s.data)
    let r := ResourceLedger.advance List.length seen journal {} s (.rejected (9 : Nat),s.data)
    e.2.leaves = [8] ∧ e.2.roots = [1] ∧ r.2.roots = [] := ⟨rfl,rfl,rfl⟩

/-- Competing failures demonstrate the first-error policy at each boundary:
spent before missing root on one row, individual roots before batch duplicates,
then duplicate spends before reused bindings, and bindings before support. -/
theorem validation_priority :
    ResourceLedger.Checks.preflight errors original [(90,999),(90,999)] [] [] = some 190 ∧
    ResourceLedger.Checks.preflight errors original [(10,999),(10,1)] [] [] = some 1199 ∧
    ResourceLedger.Checks.preflight errors original [(10,1),(10,1)] [(true,true),(true,false)] [] = some 300 ∧
    ResourceLedger.Checks.preflight errors original [] [(true,true),(true,false)] [some false] = some 400 ∧
    ResourceLedger.Checks.preflight errors original [] [] [none,some false] = some 600 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Resources
end LEE.Component.PublicLedger.Examples
