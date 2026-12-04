import PreparedSettlement

/-! The valid private root names every private-to-public sender. A public
replay from any live cells can then refuse only at a public child, a boundary
comparison, or the final cursor check. In the v0.4.1 fragment the child's
ordinary program refusal models a charged guest error. The release classifies
an unknown program at the transaction root and malformed admission separately
(`lee/state_machine/src/error.rs:96–110,125–151`). The model's synthetic
unnamed input cannot be stored in a tagged proved-call envelope. -/
set_option autoImplicit false
namespace LEE.V041.ReplaySettlement
open WorkStack Tagged SettlementAtomicity

inductive PublicFailure : Tagged.Error → Prop where
  | handler (receiver : Nat) : PublicFailure (.handler (.visible receiver))
  | boundary (offset : Nat) : PublicFailure (.boundaryMismatch offset)
  | callback (offset : Nat) : PublicFailure (.crossMessageMismatch offset)
  | trailing : PublicFailure .incompleteBoundary

private theorem step_failure {h w q e} (orig : FlatRefinement.PublicOrigins w)
    (ended : publicStep h w q = .inl (.error e)) : PublicFailure e := by
  obtain ⟨stack,s,i⟩ := q
  cases stack with
  | nil =>
    simp only [publicStep,step] at ended
    split at ended <;> cases ended
    exact .trailing
  | cons frame tail =>
    cases frame with
    | deliver job =>
      cases job with
      | pub d =>
        simp only [publicStep,step,publicDeliver,fire] at ended
        split at ended <;> cases ended
        exact .handler _
      | priv d =>
        simp only [publicStep,step,publicDeliver] at ended
        split at ended
        · split at ended <;> cases ended
          exact .callback _
        · cases ended; exact .boundary _
    | resume c =>
      cases c with
      | endPublic | endPrivate =>
        simp [publicStep,step,publicResume] at ended
        split at ended <;> cases ended
        exact .boundary _
      | replay atRoot =>
        simp only [publicStep,step,publicResume] at ended
        split at ended
        · rename_i d eq
          obtain ⟨n,named⟩ := orig d (List.mem_of_getElem? eq)
          simp [named] at ended
        · split at ended <;> cases ended
          exact .boundary _

theorem public_failure_of_origins {h w s e} (orig : FlatRefinement.PublicOrigins w)
    (failed : .error e ∈ publicRun h s w) : PublicFailure e := by
  have fromAny {q} (ran : Graph (publicStep h w) q (.error e)) : PublicFailure e := by
    generalize eq : (Except.error e : Except Tagged.Error Side) = out at ran
    induction ran with
    | stop ended => exact step_failure orig (eq ▸ ended)
    | next _ _ ih => exact ih eq
  exact fromAny (mem_eval_iff.mp failed)

theorem PublicFailure.charged {e} (f : PublicFailure e) : (fault e).charged = true := by
  cases f <;> rfl

/-- Prepared guest failure is fee-eligible for every live public head.
Admission, funding, fee replay and application are additional gates. -/
theorem prepared_replay_charged {p g s e} (fixed : Preparation.Valid p g)
    (failed : .error e ∈ publicRun (erase g) s p.word) : (fault e).charged = true :=
  (public_failure_of_origins (Tagged.private_success_iff.mp fixed).publicOrigins failed).charged

/-- Even a different private guest, receiver, starting cell map and set of
predictions cannot prepare the same word if its actual public replay returned
an uncharged first error. -/
theorem uncharged_word_unpreparable {h s w e} (failed : .error e ∈ publicRun h s w)
    (uncharged : (fault e).charged = false) (priv : Handler) (receiver message : Nat)
    (start : Side) (groups : Groups) (final : Side) :
    .ok (w,final) ∉ privateRun priv receiver message start groups := by
  intro made
  have yes := (public_failure_of_origins (Tagged.private_success_iff.mp made).publicOrigins failed).charged
  simp [uncharged] at yes

end LEE.V041.ReplaySettlement
