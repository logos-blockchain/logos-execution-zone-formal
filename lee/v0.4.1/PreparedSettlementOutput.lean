import ReplaySettlement
import FlatRefinement
import ComponentSettlement

/-! Exact effect order from an accepted whole trace. The ideal log supplies the actor,
delivery and observed prestate of each actual activation, in chronological order. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement
open WorkStack (Actor Side)
open SettlementAtomicity hiding settle
open LEE.Component.SettlementOutput
open FlatRefinement (Event side sideLog logEntry ports request)

theorem selected_output (program g pre p env pub) :
    let tx := transaction program g p env
    let d := mainDiff pre tx (stage program g pre pub)
    (⟨d.events, d.published⟩ : Effects Nat Publication) =
      localOutput (effects program g) (tagLog .visible pub.inputs) p.entries := rfl

def eventEntry (e : Event) : Actor × Entry := (e.1.target,logEntry e)

private theorem tags_select (b : Bool) (es : List Event) :
    tagLog (if b then Actor.visible else Actor.hidden) (sideLog b es) =
      (es.filter (fun e => side e.1.target == b)).map eventEntry := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨⟨sender,a,message⟩,pre⟩ := e
    cases a <;> cases b <;>
      simp_all [tagLog,sideLog,eventEntry,logEntry,FlatRefinement.toCall,
        FlatRefinement.side,Refinement.publicSide,FlatRefinement.number,Refinement.number] <;> exact ih

def wholeEffects (program g) (es : List Event) :=
  wholeOutput (fun e : Event => side e.1.target) (fun e => effects program g (eventEntry e)) es

theorem wholeEffects_sideLogs (program g es) :
    wholeEffects program g es = localOutput (effects program g)
      (tagLog .visible (sideLog true es)) (tagLog .hidden (sideLog false es)) := by
  change _ = localOutput _ (tagLog (if true then Actor.visible else Actor.hidden) _)
    (tagLog (if false then Actor.visible else Actor.hidden) _)
  rw [tags_select true,tags_select false]
  simp [wholeEffects,wholeOutput_filter,localOutput,List.flatMap_map,Function.comp_def]

/-- The chronological whole trace agrees with the selected release diff on its exact
public receipt and on its complete public-then-private publication list. -/
theorem whole_output_of_accepted {g pre p pub}
    (accepted : FlatWorkStack.Accepted (erase g) p.receiver p.message p.initial
      (publicSide pre) p.groups p.word p.final pub) (program env) :
    ∃ es, .ok (⟨ports p.word,es⟩,Refinement.cells p.final pub) ∈
          Component.Whole.execute side (FlatRefinement.program (erase g))
            (Refinement.cells p.initial (publicSide pre)) (request p.receiver p.message) ∧
      wholeEffects program g es =
        (let d := mainDiff pre (transaction program g p env) (stage program g pre pub)
         (⟨d.events,d.published⟩ : Effects Nat Publication)) := by
  obtain ⟨es,run,priv,publ⟩ := FlatRefinement.some_groups_iff_component.mp ⟨_,accepted⟩
  refine ⟨es,run,?_⟩
  rw [selected_output,wholeEffects_sideLogs]
  change _ = localOutput _ (tagLog _ pub.inputs) (tagLog _ (p.final.inputs.drop p.initial.inputs.length))
  simp only [priv,publ,publicSide,List.nil_append,List.drop_left]

theorem applied_whole_output {g pre live p pub program env root f xs}
    (accepted : FlatWorkStack.Accepted (erase g) p.receiver p.message p.initial
      (publicSide pre) p.groups p.word p.final pub)
    (applied : Applied root live (mainDiff pre (transaction program g p env)
      (stage program g pre pub)) f xs) :
    ∃ es, .ok (⟨ports p.word,es⟩,Refinement.cells p.final pub) ∈
        Component.Whole.execute side (FlatRefinement.program (erase g))
          (Refinement.cells p.initial (publicSide pre)) (request p.receiver p.message) ∧
      xs = (wholeEffects program g es).events ∧
      f.publications = live.publications ++ (((wholeEffects program g es).publications.zipIdx
        (live.leaves.length + env.notes.length)).map fun (pub,i) => (i,pub)) := by
  obtain ⟨es,run,outputs⟩ := whole_output_of_accepted accepted program env
  refine ⟨es,run,?_,?_⟩
  · rw [outputs]; exact applied.events
  · rw [outputs]
    have eq := applied.publications
    change f.publications = live.publications ++
      (((mainDiff pre (transaction program g p env) (stage program g pre pub)).published.zipIdx
        (live.leaves.length + (env.notes ++ []).length)).map fun (pub,i) => (i,pub)) at eq
    simpa only [List.append_nil] using eq

end LEE.V041.ReplaySettlement
