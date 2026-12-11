import PP.Circuit.Commitment
import PP.Circuit.MerkleTree

/-!
# Withdraw, copied from Privacy Pools v1

Source: `packages/circuits/circuits/withdraw.circom` at `v1.3.0`
(`c312dcd58f6ad085204be61923c49f8065e4e9ae`, blob `5b596cb85c`). Line-by-line map:
`docs/mirror-map.md`.

```
template Withdraw(maxTreeDepth) {
  signal input withdrawnValue;                   // Value being withdrawn
  signal input stateRoot;                        // A known state root
  signal input stateTreeDepth;                   // Current state tree depth
  signal input ASPRoot;                          // Latest ASP root
  signal input ASPTreeDepth;                     // Current ASP tree depth
  signal input context;                          // keccak256(IPrivacyPool.Withdrawal, scope) % SNARK_SCALAR_FIELD
  signal input label;                            // keccak256(scope, nonce) % SNARK_SCALAR_FIELD
  signal input existingValue;                    // Value of the existing commitment
  signal input existingNullifier;                // Nullifier of the existing commitment
  signal input existingSecret;                   // Secret of the existing commitment
  signal input newNullifier;                     // Nullifier for the new commitment
  signal input newSecret;                        // Secret for the new commitment
  signal input stateSiblings[maxTreeDepth];      // Siblings of the state tree
  signal input stateIndex;                       // Indices for the state tree
  signal input ASPSiblings[maxTreeDepth];        // Siblings of the ASP tree
  signal input ASPIndex;                         // Indices for the ASP tree
  signal output newCommitmentHash;               // Hash of new commitment
  signal output existingNullifierHash;           // Hash of the existing commitment nullifier

  // 1. Compute existing commitment
  component existingCommitmentHasher = CommitmentHasher();
  existingCommitmentHasher.value <== existingValue;
  existingCommitmentHasher.label <== label;
  existingCommitmentHasher.nullifier <== existingNullifier;
  existingCommitmentHasher.secret <== existingSecret;
  signal existingCommitment <== existingCommitmentHasher.commitment;

  // 2. Output existing nullifier hash
  existingNullifierHash <== existingCommitmentHasher.nullifierHash;

  // 3. Verify existing commitment is in state tree
  component stateRootChecker = LeanIMTInclusionProof(maxTreeDepth);
  stateRootChecker.leaf <== existingCommitment;
  stateRootChecker.leafIndex <== stateIndex;
  stateRootChecker.siblings <== stateSiblings;
  stateRootChecker.actualDepth <== stateTreeDepth;

  stateRoot === stateRootChecker.out;

  // 4. Verify label is in ASP tree
  component ASPRootChecker = LeanIMTInclusionProof(maxTreeDepth);
  ASPRootChecker.leaf <== label;
  ASPRootChecker.leafIndex <== ASPIndex;
  ASPRootChecker.siblings <== ASPSiblings;
  ASPRootChecker.actualDepth <== ASPTreeDepth;

  ASPRoot === ASPRootChecker.out;

  // 5. Check the withdrawn amount is valid
  signal remainingValue <== existingValue - withdrawnValue;
  component remainingValueRangeCheck = Num2Bits(128);
  remainingValueRangeCheck.in <== remainingValue;
  _ <== remainingValueRangeCheck.out;
  component withdrawnValueRangeCheck = Num2Bits(128);
  withdrawnValueRangeCheck.in <== withdrawnValue;
  _ <== withdrawnValueRangeCheck.out;

  // 6. Check existing and new nullifier don't match
  component nullifierEqualityCheck = IsEqual();
  nullifierEqualityCheck.in[0] <== existingNullifier;
  nullifierEqualityCheck.in[1] <== newNullifier;
  nullifierEqualityCheck.out === 0;

  // 7. Compute new commitment
  component newCommitmentHasher = CommitmentHasher();
  newCommitmentHasher.value <== remainingValue;
  newCommitmentHasher.label <== label;
  newCommitmentHasher.nullifier <== newNullifier;
  newCommitmentHasher.secret <== newSecret;

  // 8. Output new commitment hash
  newCommitmentHash <== newCommitmentHasher.commitment;
  _ <== newCommitmentHasher.nullifierHash;

  // 9. Square context for integrity
  signal contextSquared <== context * context;
}
```

Conventions as in `PP/Circuit/Commitment.lean`. A signal assigned from another signal is that
signal (`existingCommitment`, the outputs). A signal assigned from an expression with `<==` is a
new witness with its constraint (`remainingValue`, `contextSquared`). `_ <== x.out` discards the
output. The deployed instance is `Withdraw(32)`.
-/

namespace PP.Withdraw

open Specs.Poseidon (F BN254_PRIME)

structure Inputs (maxTreeDepth : ℕ) (F : Type) where
  withdrawnValue : F
  stateRoot : F
  stateTreeDepth : F
  ASPRoot : F
  ASPTreeDepth : F
  context : F
  label : F
  existingValue : F
  existingNullifier : F
  existingSecret : F
  newNullifier : F
  newSecret : F
  stateSiblings : Vector F maxTreeDepth
  stateIndex : F
  ASPSiblings : Vector F maxTreeDepth
  ASPIndex : F
deriving ProvableStruct

structure Outputs (F : Type) where
  newCommitmentHash : F
  existingNullifierHash : F
deriving ProvableStruct

theorem two_pow_128_lt : 2^128 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

def main (maxTreeDepth : ℕ) (hn : 2^maxTreeDepth < BN254_PRIME)
    (input : Var (Inputs maxTreeDepth) F) : Circuit F (Var Outputs F) := do
  -- 1. Compute existing commitment
  let existingCommitmentHasher ← PP.Commitment.circuit
    { value := input.existingValue, label := input.label,
      nullifier := input.existingNullifier, secret := input.existingSecret }
  let existingCommitment := existingCommitmentHasher.commitment
  -- 2. Output existing nullifier hash (returned below)
  -- 3. Verify existing commitment is in state tree
  let stateRootChecker ← PP.MerkleTree.circuit maxTreeDepth hn
    { leaf := existingCommitment, leafIndex := input.stateIndex,
      siblings := input.stateSiblings, actualDepth := input.stateTreeDepth }
  input.stateRoot === stateRootChecker
  -- 4. Verify label is in ASP tree
  let ASPRootChecker ← PP.MerkleTree.circuit maxTreeDepth hn
    { leaf := input.label, leafIndex := input.ASPIndex,
      siblings := input.ASPSiblings, actualDepth := input.ASPTreeDepth }
  input.ASPRoot === ASPRootChecker
  -- 5. Check the withdrawn amount is valid
  let remainingValue <== input.existingValue - input.withdrawnValue
  let _ ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt remainingValue
  let _ ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.withdrawnValue
  -- 6. Check existing and new nullifier don't match
  let nullifierEqualityCheck ← Circomlib.IsEqual.circuit (input.existingNullifier, input.newNullifier)
  nullifierEqualityCheck === 0
  -- 7. Compute new commitment
  let newCommitmentHasher ← PP.Commitment.circuit
    { value := remainingValue, label := input.label,
      nullifier := input.newNullifier, secret := input.newSecret }
  -- 9. Square context for integrity
  let _contextSquared <== input.context * input.context
  -- 2. and 8. Output signals
  return { newCommitmentHash := newCommitmentHasher.commitment,
           existingNullifierHash := existingCommitmentHasher.nullifierHash }

/-! ## What the template computes

Assembled from the parts' own descriptions (`PP.Commitment.Spec`, `PP.MerkleTree.Spec`, the
CLean specs of Num2Bits and IsEqual) and the template's comments. The depth inputs only enter
through `PP.MerkleTree.Spec`'s conditional clause. `context` only enters through
`contextSquared`, which no clause mentions. -/

open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)

/-- The commitment hash, as `PP.Commitment.Spec` describes it. -/
def commitmentOf (value label nullifier secret : F) : F :=
  poseidon params_t4 #v[value, label, poseidon params_t3 #v[nullifier, secret]]

def Spec (maxTreeDepth : ℕ) (input : Inputs maxTreeDepth F) (output : Outputs F) : Prop :=
  -- 1., 2. existing commitment and its nullifier hash
  output.existingNullifierHash = poseidon params_t2 #v[input.existingNullifier] ∧
  -- 3. existing commitment is in the state tree
  PP.MerkleTree.Spec maxTreeDepth
    { leaf := commitmentOf input.existingValue input.label input.existingNullifier
        input.existingSecret,
      leafIndex := input.stateIndex, siblings := input.stateSiblings,
      actualDepth := input.stateTreeDepth } input.stateRoot ∧
  -- 4. label is in the ASP tree
  PP.MerkleTree.Spec maxTreeDepth
    { leaf := input.label, leafIndex := input.ASPIndex, siblings := input.ASPSiblings,
      actualDepth := input.ASPTreeDepth } input.ASPRoot ∧
  -- 5. range checks
  (input.existingValue - input.withdrawnValue).val < 2^128 ∧
  input.withdrawnValue.val < 2^128 ∧
  -- 6. nullifiers differ
  input.existingNullifier ≠ input.newNullifier ∧
  -- 7., 8. new commitment
  output.newCommitmentHash =
    commitmentOf (input.existingValue - input.withdrawnValue) input.label input.newNullifier
      input.newSecret

/-- What an honest prover supplies: the parts' prover assumptions, the roots that the constraints
force, valid amounts and distinct nullifiers. `maxTreeDepth < 2^6` is a condition on the
parameter (32 when deployed). -/
def ProverAssumptions (maxTreeDepth : ℕ) (input : Inputs maxTreeDepth F) : Prop :=
  let existing := commitmentOf input.existingValue input.label input.existingNullifier
    input.existingSecret
  PP.MerkleTree.ProverAssumptions maxTreeDepth
    { leaf := existing, leafIndex := input.stateIndex, siblings := input.stateSiblings,
      actualDepth := input.stateTreeDepth } ∧
  input.stateRoot = PP.MerkleTree.rootSpec existing input.stateSiblings
    (Utils.Bits.fieldToBits maxTreeDepth input.stateIndex) ∧
  PP.MerkleTree.ProverAssumptions maxTreeDepth
    { leaf := input.label, leafIndex := input.ASPIndex, siblings := input.ASPSiblings,
      actualDepth := input.ASPTreeDepth } ∧
  input.ASPRoot = PP.MerkleTree.rootSpec input.label input.ASPSiblings
    (Utils.Bits.fieldToBits maxTreeDepth input.ASPIndex) ∧
  (input.existingValue - input.withdrawnValue).val < 2^128 ∧
  input.withdrawnValue.val < 2^128 ∧
  input.existingNullifier ≠ input.newNullifier

instance elaborated (maxTreeDepth : ℕ) (hn : 2^maxTreeDepth < BN254_PRIME) :
    ElaboratedCircuit F (Inputs maxTreeDepth) Outputs (main maxTreeDepth hn) := by
  elaborate_circuit

/-- Hypotheses: `hn` only (`2^maxTreeDepth < p`; closes by computation at `maxTreeDepth = 32`, see
`PP.Export.Withdraw.two_pow_depth_lt`). -/
theorem soundness (maxTreeDepth : ℕ) (hn : 2^maxTreeDepth < BN254_PRIME) :
    GeneralFormalCircuit.Soundness F (Input := Inputs maxTreeDepth) (Output := Outputs)
      (main maxTreeDepth hn) (fun _ _ => True)
      (fun input output _ => Spec maxTreeDepth input output) := by
  circuit_proof_start [PP.MerkleTree.circuit, PP.Commitment.circuit, Circomlib.Num2Bits.circuit,
    Circomlib.IsEqual.circuit]
  obtain ⟨⟨hN1, hC1⟩, hM1, hR1, hM2, hR2, hRem, ⟨hRange, -⟩, ⟨hW, -⟩, hEqOut, hZero, ⟨-, hC2⟩, -⟩ :=
    h_holds
  subst hR1 hR2
  dsimp only at hN1 hC1 hC2
  rw [show _ = commitmentOf input_existingValue input_label input_existingNullifier
    input_existingSecret from hC1] at hM1
  refine ⟨Eq.trans (congrArg env.get ?_) hN1, hM1, hM2,
    lt_of_eq_of_lt (congrArg ZMod.val (Eq.trans (congrArg env.get ?_) hRem).symm) hRange, hW,
    fun h => ?_, ?_⟩
  · omega
  · omega
  · have h' := hEqOut.symm.trans (Eq.trans (congrArg env.get ?_) hZero)
    · simp [h] at h'
    · omega
  · unfold commitmentOf
    refine Eq.trans (congrArg env.get ?_) (hC2.trans (congrArg (fun z => poseidon params_t4
      #v[z, input_label, poseidon params_t3 #v[input_newNullifier, input_newSecret]])
      (Eq.trans (congrArg env.get ?_) hRem)))
    · omega
    · omega

/-- Hypotheses: `hn` and `ProverAssumptions`. The latter contains
`PP.MerkleTree.ProverAssumptions` for both trees, so it discharges the Merkle completeness
assumptions for both `LeanIMTInclusionProof` instances. -/
theorem completeness (maxTreeDepth : ℕ) (hn : 2^maxTreeDepth < BN254_PRIME) :
    GeneralFormalCircuit.Completeness F (Input := Inputs maxTreeDepth) (Output := Outputs)
      (main maxTreeDepth hn) (fun input _ _ => ProverAssumptions maxTreeDepth input)
      (fun _ _ _ => True) := by
  circuit_proof_start [PP.MerkleTree.circuit, PP.Commitment.circuit, Circomlib.Num2Bits.circuit,
    Circomlib.IsEqual.circuit]
  obtain ⟨⟨-, hC1⟩, hM1, hM2, hRem, -, -, hEq, -, hCtx⟩ := h_env
  obtain ⟨hPA1, hR1, hPA2, hR2, hRange, hW, hne⟩ := h_assumptions
  dsimp only at hC1
  rw [show _ = commitmentOf input_existingValue input_label input_existingNullifier
    input_existingSecret from hC1] at hM1 ⊢
  refine ⟨hPA1, hR1.trans (hM1 hPA1).2.1.symm, hPA2, hR2.trans (hM2 hPA2).2.1.symm,
    Eq.trans (congrArg env.get ?_) hRem,
    lt_of_eq_of_lt (congrArg ZMod.val (Eq.trans (congrArg env.get ?_) hRem)) hRange, hW,
    Eq.trans (congrArg env.get ?_) (hEq.trans (by simp [hne])), Eq.trans (congrArg env.get ?_) hCtx⟩
  all_goals omega

def circuit (maxTreeDepth : ℕ) (hn : 2^maxTreeDepth < BN254_PRIME) :
    GeneralFormalCircuit F (Inputs maxTreeDepth) Outputs where
  main := main maxTreeDepth hn
  elaborated := elaborated maxTreeDepth hn
  Spec input out _ := Spec maxTreeDepth input out
  ProverAssumptions input _ _ := ProverAssumptions maxTreeDepth input
  soundness := soundness maxTreeDepth hn
  completeness := completeness maxTreeDepth hn

end PP.Withdraw
