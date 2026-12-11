import PP.Main

/-!
# Flat-constraint bridges for the withdrawal circuit at depth 32

The objects of `PP/Main.lean` (`PP.Main.Withdraw.inputVars`, `ops`, `outputVars`) against the
circuit's `Spec` and `ProverAssumptions`, by CLean's own bridges (`Clean/Circuit/Foundations.lean`),
exactly as `PP/Top/Commitment.lean` does for the commitment circuit:

- soundness: `GeneralFormalCircuit.spec_of_constraintsHold`, given the flat guarantees. The
  circuit has no channel interactions with guarantees (`channelsWithGuarantees = []`), so the
  guarantees follow from `FormalCircuitBase.in_channels_or_guarantees_full` (`fullGuarantees`).
- completeness: `GeneralFormalCircuit.exists_constraintsHold`, the honest prover environment
  built from the circuit's witness generators (empty prover data, default hint), with the input
  at variables `0` to `77`.
-/

namespace PP.Top.WithdrawFlat

open PP.Main.Withdraw (inputVars ops outputVars numInputs depth two_pow_depth_lt)

/-- The flat guarantees hold in every environment: no interaction has guarantees. -/
theorem fullGuarantees (env : Environment PP.Main.F) : ops.FullGuarantees env := by
  have h := (PP.Withdraw.circuit depth two_pow_depth_lt).base.in_channels_or_guarantees_full
    inputVars numInputs env
  have hc : (PP.Withdraw.circuit depth two_pow_depth_lt).base.channelsWithGuarantees = [] := rfl
  rw [hc] at h
  intro i hi
  rcases h i hi with h | h
  · simp at h
  · exact h

/-- Flat constraints imply the circuit's `Spec` on the inputs and outputs. -/
theorem flat_sound (env : Environment PP.Main.F) (h : ops.ConstraintsHold env) :
    PP.Withdraw.Spec 32 (eval env inputVars) (eval env outputVars) :=
  ((PP.Withdraw.circuit depth two_pow_depth_lt).spec_of_constraintsHold numInputs env inputVars
    trivial h (fullGuarantees env)).1

/-- Every input that meets the prover assumptions has an environment that holds it and satisfies
the flat constraints. -/
theorem flat_complete (i : PP.Withdraw.Inputs 32 PP.Main.F)
    (hi : PP.Withdraw.ProverAssumptions 32 i) :
    ∃ env : Environment PP.Main.F, ops.ConstraintsHold env ∧ eval env inputVars = i := by
  obtain ⟨env, -, -, h_in, h_c, -⟩ :=
    (PP.Withdraw.circuit depth two_pow_depth_lt).exists_constraintsHold i (.empty _) default hi
  refine ⟨env.toEnvironment, h_c, ?_⟩
  rw [ProvableType.eval_varFromOffset_prover] at h_in
  rw [PP.Main.Withdraw.inputVars, ProvableType.eval_varFromOffset]
  exact h_in

end PP.Top.WithdrawFlat
