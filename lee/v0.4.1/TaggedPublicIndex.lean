import TaggedPublicControl

/-! # Correspondence between the public boundary suffix and the tagged cursor -/
set_option autoImplicit false
namespace LEE.V041.Tagged.PublicControl
open WorkStack

private abbrev Frame := Item PublicCont

mutual
private def waitStack : Wait → List Frame
  | .root => [.resume (.replay true)]
  | .callback a => .resume (.replay false) :: .resume .endPrivate :: activeStack a
private def activeStack : Active → List Frame
  | .job j a => .deliver j :: activeStack a
  | .close k => .resume .endPublic :: waitStack k
end

private def config (p : Phase) (s : Side) (i : Nat) : PublicCfg :=
  ⟨match p with | .active a => activeStack a | .wait k => waitStack k, s, i⟩

private theorem batch (sent : List Job) (a : Active) :
    activeStack (sent.foldr Active.job a) = sent.map Item.deliver ++ activeStack a := by
  induction sent with
  | nil => rfl
  | cons j js ih => simp [activeStack, ih]

private theorem lookup (pre rest : List Token) :
    (pre ++ rest)[pre.length]? = rest.head? := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, ← List.head?_eq_getElem?]

private theorem more {h full q q' v} (advance : publicStep h full q = .inr q')
    (tail : Graph (publicStep h full) q' (.ok v)) :
    Graph (publicStep h full) q (.ok v) := .next advance tail

private theorem advancePrefix {pre rest : List Token} {t : Token} {P : List Token → Nat → Prop} :
    P ((pre ++ [t]) ++ rest) (pre ++ [t]).length ↔ P (pre ++ t :: rest) (pre.length+1) := by
  rw [List.append_assoc,List.length_append]
  rfl

private theorem sound {h p s w v} (run : Run h p s w v) (pre : List Token) :
    Graph (publicStep h (pre ++ w)) (config p s pre.length) (.ok v) := by
  induction run generalizing pre with
  | @done s =>
    have endWord : pre[pre.length]? = none := by simp [List.getElem?_eq_none]
    apply Graph.next (q' := ⟨[],s,pre.length⟩)
    · simp [publicStep, step, config, waitStack, publicResume, endWord]
    · exact .stop (by simp [publicStep, step])
  | @incoming k s d w v named _ ih =>
    apply more (q' := config (.active (.job (.pub d) (.close k))) s (pre.length + 1))
    · cases k <;> simp [publicStep, step, config, waitStack, activeStack, publicResume, lookup, named]
    · exact (advancePrefix (P := fun word i => Graph (publicStep h word) (config _ s i) (.ok v))).mp
        (ih (pre ++ [.toPublic d]))
  | @resume a s w v _ ih =>
    apply more (q' := ⟨.resume .endPrivate :: activeStack a,s,pre.length⟩)
    · simp [publicStep, step, config, waitStack, publicResume, lookup]
    apply more (q' := config (.active a) s (pre.length + 1))
    · simp [publicStep, step, config, publicResume, lookup]
    · exact (advancePrefix (P := fun word i => Graph (publicStep h word) (config _ s i) (.ok v))).mp
        (ih (pre ++ [.endPrivate]))
  | @fire d a s u sent w v dispatched _ ih =>
    apply more (q' := config (.active (sent.foldr Active.job a)) u pre.length)
    · simp [publicStep, step, config, activeStack, publicDeliver, Tagged.fire, dispatched, batch]
    · exact ih pre
  | @callback d a s w v named _ ih =>
    apply more (q' := config (.wait (.callback a)) s (pre.length + 1))
    · simp [publicStep, step, config, activeStack, waitStack, publicDeliver, lookup, named]
    · exact (advancePrefix (P := fun word i => Graph (publicStep h word) (config _ s i) (.ok v))).mp
        (ih (pre ++ [.toPrivate d]))
  | @close k s w v _ ih =>
    apply more (q' := config (.wait k) s (pre.length + 1))
    · simp [publicStep, step, config, activeStack, publicResume, lookup]
    · exact (advancePrefix (P := fun word i => Graph (publicStep h word) (config _ s i) (.ok v))).mp
        (ih (pre ++ [.endPublic]))

private abbrev Finishes (h : Handler) (v : Side) (n : Nat) (p : Phase)
    (s : Side) (word : List Token) (i : Nat) :=
  fuel (publicStep h word) n (config p s i) = some (.ok v)

private theorem complete (h : Handler) (v : Side) (n : Nat) (p : Phase)
    (s : Side) (pre w : List Token)
    (ok : Finishes h v n p s (pre ++ w) pre.length) : Run h p s w v := by
  induction n using Nat.strong_induction_on generalizing p s pre w with
  | h n ih =>
    cases n with
    | zero => cases ok
    | succ n =>
      have after {m : Nat} (less : m < n+1) {ph : Phase} {state : Side} {t rest}
          (more : Finishes h v m ph state (pre ++ t :: rest) (pre.length+1)) :
          Run h ph state rest v :=
        ih _ less _ _ (pre ++ [t]) _
          ((advancePrefix (P := Finishes h v m ph state)).mpr more)
      cases p with
      | active a =>
        cases a with
        | job j rest =>
          cases j with
          | pub d =>
            cases handled : dispatch h .visible d s with
            | none => simp [Finishes, fuel, publicStep, step, config, activeStack, publicDeliver,
                            Tagged.fire, handled] at ok
            | some ans =>
              obtain ⟨u,jobs⟩ := ans
              apply Run.fire handled
              apply ih n (by omega) _ u pre
              simpa [Finishes, fuel, publicStep, step, config, activeStack, publicDeliver,
                Tagged.fire, handled, batch] using ok
          | priv d =>
            cases w with
            | nil => simp [Finishes, fuel, publicStep, step, config, activeStack, publicDeliver,
                           List.getElem?_eq_none] at ok
            | cons tok w =>
              cases tok <;> simp [Finishes, fuel, publicStep, step, config, activeStack,
                publicDeliver, lookup] at ok
              rename_i predicted
              by_cases guard : d.sender.isSome = true ∧ d = predicted
              · obtain ⟨named,rfl⟩ := guard
                apply Run.callback named
                apply after (m := n) (by omega) (t := .toPrivate d)
                simpa [Finishes, publicStep, config, waitStack, named] using ok
              · simp [guard] at ok
        | close k =>
          cases w with
          | nil => simp [Finishes, fuel, publicStep, step, config, activeStack, publicResume,
                         List.getElem?_eq_none] at ok
          | cons tok w =>
            cases tok <;> simp [Finishes, fuel, publicStep, step, config, activeStack, publicResume, lookup] at ok
            apply Run.close
            apply after (m := n) (by omega) (t := .endPublic)
            simpa [Finishes, publicStep, config] using ok
      | wait k =>
        cases w with
        | nil =>
          cases k with
          | root =>
            cases n <;> simp [Finishes, fuel, publicStep, step, config, waitStack, publicResume,
              List.getElem?_eq_none] at ok
            exact ok ▸ .done
          | callback a => simp [Finishes, fuel, publicStep, step, config, waitStack, publicResume,
                               List.getElem?_eq_none] at ok
        | cons tok w =>
          cases tok with
          | toPublic d =>
            by_cases named : d.sender.isSome = true
            · apply Run.incoming named
              apply after (m := n) (by omega) (t := .toPublic d)
              cases k <;> simpa [Finishes, fuel, publicStep, step, config, waitStack, activeStack,
                publicResume, lookup, named] using ok
            · cases k <;> simp [Finishes, fuel, publicStep, step, config, waitStack, publicResume,
                lookup, named] at ok
          | toPrivate d | endPublic =>
            cases k <;> cases n <;> simp [Finishes, fuel, publicStep, step, config, waitStack,
              publicResume, lookup, List.length_append] at ok
          | endPrivate =>
            cases k with
            | root =>
              cases n <;> simp [Finishes, fuel, publicStep, step, config, waitStack, publicResume,
                lookup, List.length_append] at ok
            | callback a =>
              cases n with
              | zero => simp [Finishes, fuel, publicStep, step, config, waitStack, publicResume, lookup] at ok
              | succ m =>
                apply Run.resume
                apply after (m := m) (by omega) (t := .endPrivate)
                simpa [Finishes, fuel, publicStep, step, config, waitStack, publicResume, lookup] using ok

theorem public_iff_control {h s w v} :
    .ok v ∈ publicRun h s w ↔ Run h (.wait .root) s w v := by
  constructor
  · intro accepted
    obtain ⟨n,ran⟩ := public_iff_fuel.mp accepted
    exact complete h v n _ s [] w ran
  · intro run
    exact mem_eval_iff.mpr (sound run [])

end LEE.V041.Tagged.PublicControl
