import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import Clean.Circomlib.Poseidon

/-!
# Seeded bugs in the CommitmentHasher copy

`honest` is the text of `PP/Circuit/Commitment.lean`'s `main` (proof omitted); `m1` to `m6` each change it by one
realistic bug. This file does not import `PP`, so that it runs without building the proof: the check that
`honest` is the copy is that its export is byte-identical to the export of the copy
(`tools/match-lean-mutants.sh` compares sha256 of `commitment.r1cs` and `commitment.wasm`).

Run: `lake env lean --run match/Mutants/Commitment.lean <name> <dir>`; name is one of honest m1 m2 m3 m4 m5 m6.
Writes `<dir>/commitment.r1cs` and `<dir>/commitment.wasm` with CLean's Circom backend, like `PP/Export/Commitment.lean`.
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)

namespace Match.Mutants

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

abbrev Main := Var Inputs F → Circuit F (Var Outputs F)

/-- The copy, unchanged. -/
def honest : Main := fun input => do
  let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.nullifier]
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.nullifier, input.secret]
  let commitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.value, input.label, precommitmentHasher]
  return { commitment := commitmentHasher, nullifierHash := nullifierHasher }

/-- m1, swapped inputs: `value` and `label` exchanged in the commitment hash. -/
def m1 : Main := fun input => do
  let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.nullifier]
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.nullifier, input.secret]
  let commitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.label, input.value, precommitmentHasher]
  return { commitment := commitmentHasher, nullifierHash := nullifierHasher }

/-- m2, repeated input: the precommitment hashes the nullifier twice; `secret` is never used. -/
def m2 : Main := fun input => do
  let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.nullifier]
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.nullifier, input.nullifier]
  let commitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.value, input.label, precommitmentHasher]
  return { commitment := commitmentHasher, nullifierHash := nullifierHasher }

/-- m3, dropped input and wrong arity: the commitment hash is Poseidon(2) of value and precommitment; `label` is dropped. -/
def m3 : Main := fun input => do
  let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.nullifier]
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.nullifier, input.secret]
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.value, precommitmentHasher]
  return { commitment := commitmentHasher, nullifierHash := nullifierHasher }

/-- m4, wrong input: the nullifier hash is Poseidon of the `secret`. -/
def m4 : Main := fun input => do
  let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.secret]
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.nullifier, input.secret]
  let commitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.value, input.label, precommitmentHasher]
  return { commitment := commitmentHasher, nullifierHash := nullifierHasher }

/-- m5, skipped precommitment: the commitment hash takes the `nullifier` where the precommitment should be
(the precommitment is still computed, but unused). -/
def m5 : Main := fun input => do
  let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.nullifier]
  let _precommitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.nullifier, input.secret]
  let commitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.value, input.label, input.nullifier]
  return { commitment := commitmentHasher, nullifierHash := nullifierHasher }

/-- m6, wrong arity and a constant: the precommitment is Poseidon(3) of nullifier, secret and the constant 0. -/
def m6 : Main := fun input => do
  let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.nullifier]
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit #v[input.nullifier, input.secret, 0]
  let commitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.value, input.label, precommitmentHasher]
  return { commitment := commitmentHasher, nullifierHash := nullifierHasher }

def byName : String → Option Main
  | "honest" => some honest
  | "m1" => some m1
  | "m2" => some m2
  | "m3" => some m3
  | "m4" => some m4
  | "m5" => some m5
  | "m6" => some m6
  | _ => none

def numInputs : ℕ := 4
def inputNames : List String := ["value", "label", "nullifier", "secret"]

def ops (m : Main) : List (Operation F) :=
  (m (varFromOffset Inputs 0)).operations numInputs

def outputVars (m : Main) : Except String (List ℕ) :=
  let o := (m (varFromOffset Inputs 0)).output numInputs
  [o.commitment, o.nullifierHash].mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable"

end Match.Mutants

open Match.Mutants in
def main (args : List String) : IO UInt32 := do
  let name := args.headD "honest"
  let dir := args.getD 1 "match/work/lean-mutants"
  let some m := byName name | IO.eprintln s!"unknown mutant {name}"; return 1
  IO.FS.createDirAll dir
  let outs ← IO.ofExcept (outputVars m)
  let r1cs ← IO.ofExcept (compileR1CSBin BN254_PRIME numInputs inputNames outs (ops m) 4)
  IO.FS.writeBinFile (dir ++ "/commitment.r1cs") r1cs
  let wasm ← IO.ofExcept (compileModule BN254_PRIME numInputs inputNames outs (ops m) 4)
  IO.FS.writeBinFile (dir ++ "/commitment.wasm") wasm
  IO.println s!"{name}: output variables {outs}; wrote {dir}/commitment.r1cs ({r1cs.size} bytes), commitment.wasm ({wasm.size} bytes)"
  return 0
