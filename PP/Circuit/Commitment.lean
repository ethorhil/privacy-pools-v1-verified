import Clean.Circomlib.Poseidon

/-!
# CommitmentHasher, copied from Privacy Pools v1

Source: `packages/circuits/circuits/commitment.circom` at `v1.3.0`
(`c312dcd58f6ad085204be61923c49f8065e4e9ae`, blob `4ce5781542`). Line-by-line map:
`docs/mirror-map.md`.

```
template CommitmentHasher() {
  signal input value;              // Value of commitment
  signal input label;              // keccak256(pool_scope, nonce) % SNARK_SCALAR_FIELD
  signal input nullifier;          // Nullifier of commitment
  signal input secret;             // Secret of commitment

  signal output commitment;        // Commitment hash
  signal output nullifierHash;     // Nullifier hash

  // 1. Compute nullifier hash
  component nullifierHasher = Poseidon(1);
  nullifierHasher.inputs[0] <== nullifier;

  // 2. Compute precommitment
  component precommitmentHasher = Poseidon(2);
  precommitmentHasher.inputs[0] <== nullifier;
  precommitmentHasher.inputs[1] <== secret;

  // 3. Compute commitment hash
  component commitmentHasher = Poseidon(3);
  commitmentHasher.inputs[0] <== value;
  commitmentHasher.inputs[1] <== label;
  commitmentHasher.inputs[2] <== precommitmentHasher.out;

  // 4. Populate output signals
  commitment <== commitmentHasher.out;
  nullifierHash <== nullifierHasher.out;
}
```

Component inputs and outputs follow CLean's Circomlib convention: a component's input signal is
the expression passed to the subcircuit, and an output signal assigned from a component's output
is that output (`Clean/Circomlib/Comparators.lean`, `IsEqual`). No extra signal or constraint is
made for `<==` between two signals.
-/

namespace PP.Commitment

open Specs.Poseidon (F)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)

structure Inputs (F : Type) where
  value : F
  label : F
  nullifier : F
  secret : F
deriving ProvableStruct

structure Outputs (F : Type) where
  commitment : F
  nullifierHash : F
deriving ProvableStruct

def main (input : Var Inputs F) : Circuit F (Var Outputs F) := do
  -- 1. Compute nullifier hash
  let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.nullifier]
  -- 2. Compute precommitment
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.nullifier, input.secret]
  -- 3. Compute commitment hash
  let commitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.value, input.label, precommitmentHasher]
  -- 4. Populate output signals
  return { commitment := commitmentHasher, nullifierHash := nullifierHasher }

/-- What the template computes, written from its comments: the nullifier hash is Poseidon of the
nullifier, the precommitment is Poseidon of nullifier and secret, the commitment is Poseidon of
value, label and precommitment. -/
def Spec (input : Inputs F) (output : Outputs F) : Prop :=
  output.nullifierHash = poseidon params_t2 #v[input.nullifier] ∧
  output.commitment =
    poseidon params_t4 #v[input.value, input.label, poseidon params_t3 #v[input.nullifier, input.secret]]

instance elaborated : ElaboratedCircuit F Inputs Outputs main := by
  elaborate_circuit

theorem soundness : Soundness F main (fun _ => True) Spec := by
  circuit_proof_start [Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec,
    Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.Poseidon3.circuit]
  obtain ⟨h_null, h_pre, h_comm⟩ := h_holds
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc] at h_null h_pre h_comm ⊢
  refine ⟨h_null, ?_⟩
  have h := h_comm.trans
    (congrArg (fun z => poseidon params_t4 #v[input_value, input_label, z]) h_pre)
  refine Eq.trans (congrArg env.get ?_) h
  omega

theorem completeness : Completeness F main (fun _ => True) := by
  circuit_proof_start [Circomlib.Poseidon.circuit,
    Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.Poseidon3.circuit]

def circuit : FormalCircuit F Inputs Outputs where
  main := main
  elaborated := elaborated
  Spec := Spec
  soundness := soundness
  completeness := completeness

end PP.Commitment
