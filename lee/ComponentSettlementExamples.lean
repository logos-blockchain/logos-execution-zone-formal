import ComponentSettlementBranches

/-! A private root calls a public actor, which calls back privately, resulting in a
second public call. Each activation emits material and updates a cell. The last public
call can fail, after both actors have already staged effects. -/
set_option autoImplicit false
namespace LEE.Component.SettlementOutput.Examples

abbrev Payload := Effects (Nat ⊕ Nat) Nat
private def fire (bad : Bool) : Handlers Bool Nat Payload Nat (fun _ => Nat) := fun actor n d =>
  if actor then
    if d.message = 1 then .ok (⟨⟨[.inl (100+n),.inr (400+n)],[20]⟩,[⟨false,2⟩]⟩,n+1)
    else if bad then .error 77
    else .ok (⟨⟨[.inl (100+n),.inl (200+n)],[40,41]⟩,[]⟩,n+1)
  else if d.message = 0 then .ok (⟨⟨[.inl (900+n),.inr 555],[10,11]⟩,[⟨true,1⟩]⟩,n+1)
    else .ok (⟨⟨[.inl (900+n)],[30]⟩,[⟨true,3⟩]⟩,n+1)

private abbrev shape : Schema :=
  ⟨Bool,fun _ => Nat,Nat,Nat,Nat,Nat,Nat,Nat,Nat,Nat,Nat⟩
private def pre : Ledger shape :=
  ⟨⟨fun a => if a then 99 else 4,8⟩,21,[.inr 70],[7],[(9,80)]⟩
private def root : Request Bool Nat := ⟨false,0⟩
private def read (s : shape.Store) (b : Bool) : Nat := if b then s.2 else s.1 false
private def pack (s : shape.Store) (f : Bool → Nat) : shape.Store :=
  ⟨Function.update s.1 false (f false),f true⟩
private def main (bad : Bool) (s : shape.Store) :=
  wholeTrial id (fire bad) (pack s) (read s) root

private def wire : List (Bool × Port (Delivery Bool Nat)) :=
  [(false,.call ⟨some false,true,1⟩),(true,.call ⟨some true,false,2⟩),
   (false,.call ⟨some false,true,3⟩),(true,.returned),(false,.returned),(true,.returned)]

private def paid : shape.Stage :=
  ⟨⟨Function.update pre.cells.1 false 6,10⟩,⟨[108,109,209],[20,40,41,10,11,30]⟩,[408]⟩

private theorem real_run :
    ∃ tr final, .ok (tr,final) ∈ Whole.execute id (fire false) (read pre.cells) root ∧
      tr.wire = wire ∧ actorStage id (pack pre.cells) tr.events final = paid ∧
      wholeOutput (fun x => id x.1.target) Prod.snd tr.events =
        (⟨[.inl 108,.inr 408,.inl 109,.inl 209],[20,40,41,10,11,30]⟩ : Payload) := by
  have graph := Machine.Run.more (step := Whole.step id (fire false))
    (q := Whole.start id (read pre.cells) root) rfl (.more rfl (.more rfl (.more rfl
    (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.done rfl))))))))))
  exact ⟨_,_,Machine.mem_eval_iff.mpr graph,rfl,rfl,rfl⟩

private theorem real_failure : .error (.handler 77) ∈ main true pre.cells := by
  apply wholeTrial_failure
  exact Machine.mem_eval_iff.mpr (Machine.Run.more (step := Whole.step id (fire true))
    (q := Whole.start id (read pre.cells) root) rfl (.more rfl (.more rfl (.more rfl
    (.more rfl (.more rfl (.fail rfl)))))))

private def journal : Journal shape :=
  ⟨[2,3],[60,61],[99,100],[(15,1),(16,2)]⟩
private def fee : Fee shape (Failure Nat) :=
  ⟨false,16,100,fun n => if n ≥ 2 then .ok (n-2,90+n) else .error (.handler 8),
    fun n => Part.some (.ok ⟨n+2,⟨[500+n],[700+n]⟩,[800+n]⟩)⟩
private def charged : Failure Nat → Bool
  | .handler 77 => true
  | _ => false
private def rotate (n key : Nat) := n*2 + key

theorem nested_plays :
    ∃ final mine theirs,
      Plays false (sessionEndpoints id (fire false) false) (some (.start root))
        (Partition.initial id (read pre.cells) false) wire mine (Partition.initial id final false) ∧
      Plays true (sessionEndpoints id (fire false) true) none
        (Partition.initial id (read pre.cells) true) wire theirs (Partition.initial id final true) ∧
      localOutput Prod.snd theirs.flatten mine.flatten =
        ⟨[.inl 108,.inr 408,.inl 109,.inl 209],[20,40,41,10,11,30]⟩ := by
  obtain ⟨tr,final,whole,word,_,ordered⟩ := real_run
  obtain ⟨mine,theirs,left,right,trace⟩ :=
    (Partition.partition_iff id (fire false) (read pre.cells) final root tr.wire tr.events).mp whole
  refine ⟨final,mine,theirs,word ▸ left,word ▸ right,?_⟩
  rw [trace] at ordered
  exact (weave_output _ Prod.snd false mine theirs (play_home left) (play_home right)).symm.trans ordered

private theorem main_paid : .ok paid ∈ main false pre.cells := by
  obtain ⟨_,_,run,_,stage,_⟩ := real_run
  exact stage ▸ wholeTrial_success run

/-- Main keeps both private notes before the extra public note and the stable
public-then-private publication sequence. Signer rotations preserve order. -/
theorem committed_main :
    ∃ final, .main (final,[108,109,209]) ∈ settle none charged (.proof fee) journal (main false)
      (fun _ _ => none) rotate pre ∧ final.auth = 91 ∧ final.cells.1 false = 6 ∧ final.cells.2 = 10 ∧
      final.leaves = [.inr 70,.inl 60,.inl 61,.inl 408,.inr 20,.inr 40,.inr 41,.inr 10,.inr 11,.inr 30] ∧
      final.spent = [7,99,100] ∧ final.bindings = [(9,80),(15,1),(16,2)] :=
  ⟨_,(mem_settle_iff (s := shape)).mpr ⟨_,.main rfl main_paid,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Failed main had already staged updates on both sides. The charged fee instead reads
the old payer balance 4 and public value 8, retains only binding 16, and emits 508. -/
theorem committed_fee :
    ∃ final, .reverted (.handler 77) (final,[508]) ∈ settle none charged (.proof fee) journal (main true)
      (fun _ _ => none) rotate pre ∧ final.auth = 91 ∧ final.cells.1 false = 2 ∧ final.cells.1 true = 99 ∧
      final.cells.2 = 10 ∧ final.leaves = [.inr 70,.inl 94,.inl 808,.inr 708] ∧
      final.spent = [7,100] ∧ final.bindings = [(9,80),(16,2)] := by
  have replay : .ok (⟨10,⟨[508],[708]⟩,[808]⟩ : Stage Nat Nat Nat Nat) ∈ fee.replay pre.cells.2 :=
    Part.mem_some _
  exact ⟨_,(mem_settle_iff (s := shape)).mpr ⟨_,.fee rfl real_failure rfl rfl rfl replay,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- External payment retains signer rotations alone. A late validation failure after
the very same eligible fee replay retains the old authentication state as well. -/
theorem external_and_rejected :
    .reverted (.handler 77) ({pre with auth := 91},[]) ∈ settle none charged .external journal (main true)
      (fun _ _ => none) rotate pre ∧
    .rejected (.handler 456) ∈ settle none charged (.proof fee) journal (main true)
      (fun _ _ => some (.handler 456)) rotate pre := by
  constructor
  · exact (mem_settle_iff (s := shape)).mpr ⟨_,.external rfl real_failure rfl rfl,rfl⟩
  · have replay : .ok (⟨10,⟨[508],[708]⟩,[808]⟩ : Stage Nat Nat Nat Nat) ∈ fee.replay pre.cells.2 :=
      Part.mem_some _
    exact (mem_settle_iff (s := shape)).mpr ⟨_,.fee rfl real_failure rfl rfl rfl replay,rfl⟩

end LEE.Component.SettlementOutput.Examples
