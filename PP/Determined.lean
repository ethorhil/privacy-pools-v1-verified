import PP.Circuit.Commitment
import PP.Circuit.Withdraw

/-!
# The outputs are determined by the inputs

For each deployed circuit: two witness assignments that satisfy every constraint and agree on the
input values give the same output values. So no output is under-constrained. Both follow from the
soundness theorems, whose `Spec`s give each output as a function of the inputs.
-/

namespace PP

open Specs.Poseidon (F BN254_PRIME)

theorem Commitment.outputs_determined (offset : ℕ) (env₁ env₂ : Environment F)
    (input_var : Var Commitment.Inputs F) (input : Commitment.Inputs F)
    (h₁ : eval env₁ input_var = input) (h₂ : eval env₂ input_var = input)
    (hc₁ : ConstraintsHold.Soundness env₁ (Commitment.main input_var |>.operations offset))
    (hc₂ : ConstraintsHold.Soundness env₂ (Commitment.main input_var |>.operations offset)) :
    eval env₁ (ElaboratedCircuit.output Commitment.main input_var offset) =
      eval env₂ (ElaboratedCircuit.output Commitment.main input_var offset) := by
  obtain ⟨⟨hn₁, hc₁⟩, -⟩ := Commitment.soundness offset env₁ input_var input h₁ trivial hc₁
  obtain ⟨⟨hn₂, hc₂⟩, -⟩ := Commitment.soundness offset env₂ input_var input h₂ trivial hc₂
  generalize eval env₁ (ElaboratedCircuit.output Commitment.main input_var offset) = o₁ at *
  generalize eval env₂ (ElaboratedCircuit.output Commitment.main input_var offset) = o₂ at *
  cases o₁; cases o₂
  simp_all

theorem Withdraw.outputs_determined (maxTreeDepth : ℕ) (hn : 2^maxTreeDepth < BN254_PRIME)
    (offset : ℕ) (env₁ env₂ : Environment F)
    (input_var : Var (Withdraw.Inputs maxTreeDepth) F) (input : Withdraw.Inputs maxTreeDepth F)
    (h₁ : eval env₁ input_var = input) (h₂ : eval env₂ input_var = input)
    (hc₁ : ConstraintsHold.Soundness env₁
      (Withdraw.main maxTreeDepth hn input_var |>.operations offset))
    (hc₂ : ConstraintsHold.Soundness env₂
      (Withdraw.main maxTreeDepth hn input_var |>.operations offset)) :
    eval env₁ (ElaboratedCircuit.output (Withdraw.main maxTreeDepth hn) input_var offset) =
      eval env₂ (ElaboratedCircuit.output (Withdraw.main maxTreeDepth hn) input_var offset) := by
  obtain ⟨hs₁, -⟩ :=
    Withdraw.soundness maxTreeDepth hn offset env₁ input_var input h₁ trivial hc₁
  obtain ⟨hs₂, -⟩ :=
    Withdraw.soundness maxTreeDepth hn offset env₂ input_var input h₂ trivial hc₂
  obtain ⟨hn₁, -, -, -, -, -, hc₁⟩ := hs₁
  obtain ⟨hn₂, -, -, -, -, -, hc₂⟩ := hs₂
  generalize eval env₁ (ElaboratedCircuit.output (Withdraw.main maxTreeDepth hn) input_var offset)
    = o₁ at *
  generalize eval env₂ (ElaboratedCircuit.output (Withdraw.main maxTreeDepth hn) input_var offset)
    = o₂ at *
  cases o₁; cases o₂
  simp_all

end PP
