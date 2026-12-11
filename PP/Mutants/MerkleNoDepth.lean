import PP.Circuit.MerkleTree

/-!
# Mutant w4: `LeanIMTInclusionProof` without its depth check

The mutant `w4` (`match/Mutants/Withdraw.lean`, flag `depthCheck := false`)
removes these two source lines from `merkleTree.circom` and keeps everything else:

```
    component depthCheck = LessEqThan(6);   ...   depthCheck.out === 1;
```

`main` below is `PP.MerkleTree.main` without them: the same `Num2Bits(maxDepth)` and the same
`level` loop. `soundness` shows that the mutant still gives the root equation and the index range
of `PP.MerkleTree.Spec`, with no hypothesis beyond `hn` (`2^maxDepth < p`, as for every Merkle
theorem). So the depth check feeds only the depth conjunct of
`PP.MerkleTree.Spec`, and removing it changes nothing about which root an accepted input climbs
to. Not a theorem about the deployed circuit, and not part of the top theorem.
-/

namespace PP.Mutants.MerkleNoDepth

open Specs.Poseidon (F BN254_PRIME)
open PP.MerkleTree (Inputs level rootSpec level_localLength poseidon_localLength level_soundness
  foldlAcc_level foldl_of_step foldl_const_eq_ite)

def main (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (Inputs maxDepth) F) :
    Circuit F (Expression F) := do
  -- Convert leaf index to binary path
  let indices ← Circomlib.Num2Bits.circuit maxDepth hn input.leafIndex
  -- nodes[0] is leaf; for each level up to maxDepth
  let out ← Circuit.foldlRange maxDepth input.leaf (level input.siblings indices)
    ⟨501, by
      intro pair n
      simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
        Circomlib.Poseidon.circuit, Circomlib.IsZero.circuit]
      rfl⟩
  -- Output final computed root
  return out

/-- `PP.MerkleTree.Spec` without its depth conjunct. -/
def Spec (maxDepth : ℕ) (input : Inputs maxDepth F) (out : F) : Prop :=
  input.leafIndex.val < 2^maxDepth ∧
  out = rootSpec input.leaf input.siblings (Utils.Bits.fieldToBits maxDepth input.leafIndex)

instance elaborated (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    ElaboratedCircuit F (Inputs maxDepth) field (main maxDepth hn) := by
  elaborate_circuit

theorem soundness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    GeneralFormalCircuit.Soundness F (Input := Inputs maxDepth) (Output := field)
      (main maxDepth hn) (fun _ _ => True) (fun input out _ => Spec maxDepth input out) := by
  circuit_proof_start [Circomlib.Num2Bits.circuit]
  simp only [level_localLength, poseidon_localLength, Nat.reduceAdd] at h_holds ⊢
  obtain ⟨⟨h_range, h_bits⟩, h_levels⟩ := h_holds
  obtain ⟨h_leaf, -, h_sib, -⟩ := h_input
  have hbit : ∀ i : Fin maxDepth,
      Expression.eval env (Vector.mapRange maxDepth fun i => var (F := F) ⟨i₀ + i⟩)[i] =
        (Utils.Bits.fieldToBits maxDepth input_leafIndex)[i] := by
    intro i
    rw [← h_bits]
    simp [circuit_norm, Vector.getElem_mapRange]
  have hstep := fun i : Fin maxDepth => level_soundness env maxDepth (i₀ + maxDepth + i * 501)
    input_var_siblings _ _ i (by rw [hbit i]; exact Utils.Bits.fieldToBits_bits i i.isLt) (h_levels i)
  refine ⟨⟨h_range, ?_⟩, fun i => (hstep i).2⟩
  let x : ℕ → F := fun j =>
    Expression.eval env (if j = 0 then input_var_leaf else var ⟨i₀ + maxDepth + (j - 1) * 501 + 500⟩)
  have hx0 : x 0 = input_leaf := by simp [x, h_leaf]
  have hfin : Expression.eval env (Fin.foldl maxDepth
      (fun acc i => var (F := F) ⟨i₀ + maxDepth + ↑i * 501 + 2 + 496 + 2⟩) input_var_leaf) = x maxDepth := by
    rw [foldl_const_eq_ite]
    by_cases h0 : maxDepth = 0
    · simp [x, h0]
    · simp only [x, h0, ↓reduceDIte, ↓reduceIte]
  rw [hfin, rootSpec, ← hx0]
  apply foldl_of_step
  intro i
  have h1 := (hstep i).1
  rw [foldlAcc_level, hbit i] at h1
  have hs : Expression.eval env input_var_siblings[i] = input_siblings[i] := by
    rw [← h_sib]; simp [circuit_norm]
  rw [hs] at h1
  simp only [x, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  exact h1

end PP.Mutants.MerkleNoDepth
