import PP.Main

/-!
# Top theorem, commitment part: `CommitmentSound` and `CommitmentComplete`

Against the statement in `statement/`, like `PP/Main.lean`.

Both are proved for the instantiation in `PP/Main.lean` (`H`, `CAccepts`), whose `CAccepts` asks
for the FLAT constraints of the copied circuit (`Operations.ConstraintsHold`, subcircuits
included). The bridge from the flat constraints to the circuit's `Soundness` and `Completeness`
is CLean's own (`Clean/Circuit/Foundations.lean`):

- soundness: `FormalCircuit.spec_of_constraintsHold`, given the flat guarantees. The circuit has
  no channel interactions with guarantees (`channelsWithGuarantees = []`), so the guarantees
  follow from `FormalCircuitBase.in_channels_or_guarantees_full` (`fullGuarantees` below).
- completeness: `FormalCircuit.exists_constraintsHold`, the honest prover environment built from
  the circuit's witness generators, with the input at variables `0` to `3`.
-/

namespace PP.Top

open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)
open PP.Main.Commitment (inputVars ops outputVars)

/-! ## The CLean side, over `Specs.Poseidon.F` -/

/-- The flat guarantees hold in every environment: no interaction has guarantees. -/
theorem fullGuarantees (env : Environment PP.Main.F) : ops.FullGuarantees env := by
  have h := PP.Commitment.circuit.base.in_channels_or_guarantees_full inputVars 4 env
  have hc : PP.Commitment.circuit.base.channelsWithGuarantees = [] := rfl
  rw [hc] at h
  intro i hi
  rcases h i hi with h | h
  · simp at h
  · exact h

/-- Flat constraints imply the circuit's `Spec` on the inputs and outputs. -/
theorem flat_sound (env : Environment PP.Main.F) (h : ops.ConstraintsHold env) :
    PP.Commitment.Spec (eval env inputVars) (eval env outputVars) :=
  (PP.Commitment.circuit.spec_of_constraintsHold 4 env inputVars _ rfl trivial h
    (fullGuarantees env)).1

/-- Every input has an environment that holds it and satisfies the flat constraints. -/
theorem flat_complete (i : PP.Commitment.Inputs PP.Main.F) :
    ∃ env : Environment PP.Main.F, ops.ConstraintsHold env ∧ eval env inputVars = i := by
  obtain ⟨env, h_in, h_c, -⟩ := PP.Commitment.circuit.exists_constraintsHold i trivial
  refine ⟨env.toEnvironment, h_c, ?_⟩
  rw [ProvableType.eval_varFromOffset_prover] at h_in
  rw [PP.Main.Commitment.inputVars, ProvableType.eval_varFromOffset]
  exact h_in

/-! ## The statement side -/

theorem commitment_sound : PPStatement.CommitmentSound PP.Main.H PP.Main.CAccepts := by
  have key : ∀ pub w, PP.Main.CAccepts pub w →
      pub.nullifierHash = poseidon params_t2 #v[w.nullifier] ∧
      pub.commitmentHash =
        poseidon params_t4 #v[pub.value, pub.label, poseidon params_t3 #v[w.nullifier, w.secret]] := by
    intro pub w ⟨env, hc, hin, hout⟩
    have hs := flat_sound env hc
    generalize eval env inputVars = i at hs hin
    generalize eval env outputVars = o at hs hout
    subst hin hout
    exact hs
  exact ⟨fun pub w h => (key pub w h).2, fun pub w h => (key pub w h).1⟩

theorem commitment_complete : PPStatement.CommitmentComplete PP.Main.H PP.Main.CAccepts := by
  intro v l n s _ _ _ _
  obtain ⟨env, hc, hin⟩ := flat_complete ⟨v, l, n, s⟩
  refine ⟨env, hc, hin, ?_⟩
  have hs := flat_sound env hc
  generalize eval env inputVars = i at hs hin
  subst hin
  generalize eval env outputVars = o at hs ⊢
  obtain ⟨c, nh⟩ := o
  obtain ⟨h1, h2⟩ := hs
  simp only at h1 h2
  subst h1 h2
  rfl

end PP.Top
