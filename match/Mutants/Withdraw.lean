import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import Clean.Circomlib.Poseidon
import Clean.Circomlib.Bitify
import Clean.Circomlib.Comparators
import Clean.Circomlib.Mux1

/-!
# Seeded bugs in the Withdraw copy

`main` here is the text of `PP/Circuit/Withdraw.lean`'s `main` at `maxTreeDepth = 32`, together with
`PP/Circuit/Commitment.lean`'s `main` and `PP/Circuit/MerkleTree.lean`'s `main` and `level`, with the proofs
omitted and the two parts called inline (not as subcircuits). Every step that a mutant changes sits behind
a field of `Mut`; with `Mut.none` (`honest`) every step is the copy's. This file does not import `PP`
(so that it runs without building the proof): the check that `honest` is the copy is that its export is
byte-identical to the export of the copy (`tools/match-lean-mutants-withdraw.sh` compares sha256 of
`withdraw.r1cs`, and of `withdraw.wasm`).

Run: `lake env lean --run match/Mutants/Withdraw.lean <name> <dir>`; `<name>` is `honest` or one of `byName`.
Writes `<dir>/withdraw.r1cs` and `<dir>/withdraw.wasm` with CLean's Circom backend, like `PP/Export/Withdraw.lean`.
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)

namespace Match.MutantsW

instance : Fact (BN254_PRIME > 2) := ⟨by unfold BN254_PRIME BN254.scalarFieldSize; norm_num⟩

theorem two_pow_seven_lt : 2^(6+1) < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num
theorem two_pow_128_lt : 2^128 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num
theorem two_pow_32_lt : 2^32 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

/-- Which step is changed. `true` = the copy's step. -/
structure Mut where
  depthCheck : Bool := true          -- Merkle: `actualDepth <= maxDepth` check (both trees)
  leafUsed : Bool := true            -- Merkle: `nodes[0] <== leaf` (both trees)
  stateRootCheck : Bool := true      -- `stateRoot === stateRootChecker.out`
  aspRootCheck : Bool := true        -- `ASPRoot === ASPRootChecker.out`
  aspLeafIsLabel : Bool := true      -- ASP tree leaf is `label`
  remainingRange : Bool := true      -- Num2Bits(128) on `remainingValue`
  withdrawnRange : Bool := true      -- Num2Bits(128) on `withdrawnValue`
  remainingIsDifference : Bool := true -- `remainingValue <== existingValue - withdrawnValue`
  nullifierCheck : Bool := true      -- `nullifierEqualityCheck.out === 0`
  newNullifierUsed : Bool := true    -- new commitment hashes `newNullifier`
  newValueIsRemaining : Bool := true -- new commitment hashes `remainingValue`
  nullifierHashOfExisting : Bool := true -- second output is the existing commitment's nullifier hash

structure CInputs (F : Type) where
  value : F
  label : F
  nullifier : F
  secret : F
deriving ProvableStruct

structure COutputs (F : Type) where
  commitment : F
  nullifierHash : F
deriving ProvableStruct

/-- `PP.Commitment.main`. -/
def commitmentMain (input : Var CInputs F) : Circuit F (Var COutputs F) := do
  let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.nullifier]
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.nullifier, input.secret]
  let commitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.value, input.label, precommitmentHasher]
  return { commitment := commitmentHasher, nullifierHash := nullifierHasher }

structure MInputs (maxDepth : ℕ) (F : Type) where
  leaf : F
  leafIndex : F
  siblings : Vector F maxDepth
  actualDepth : F
deriving ProvableStruct

/-- `PP.MerkleTree.level`. -/
def level {maxDepth : ℕ} (siblings indices : Vector (Expression F) maxDepth)
    (node : Expression F) (i : Fin maxDepth) : Circuit F (Expression F) := do
  let hashInCorrectOrder ← Circomlib.MultiMux1.circuit 2
    { c := #v[(node, siblings[i]), (siblings[i], node)], s := indices[i] }
  let poseidon ← Circomlib.Poseidon.Poseidon2.circuit hashInCorrectOrder
  let siblingIsEmpty ← Circomlib.IsZero.circuit siblings[i]
  let next <== (node - poseidon) * siblingIsEmpty + poseidon
  return next

/-- `PP.MerkleTree.main`, with the two seeded steps. -/
def merkleMain (m : Mut) (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (MInputs maxDepth) F) :
    Circuit F (Expression F) := do
  if m.depthCheck then
    let depthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_seven_lt
      (input.actualDepth, .const (maxDepth : F))
    depthCheck === 1
  let indices ← Circomlib.Num2Bits.circuit maxDepth hn input.leafIndex
  let out ← Circuit.foldlRange maxDepth (if m.leafUsed then input.leaf else 0) (level input.siblings indices)
    ⟨501, by sorry⟩
  return out

structure WInputs (maxTreeDepth : ℕ) (F : Type) where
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

structure WOutputs (F : Type) where
  newCommitmentHash : F
  existingNullifierHash : F
deriving ProvableStruct

/-- `PP.Withdraw.main`, with the seeded steps. -/
def main (m : Mut) (maxTreeDepth : ℕ) (hn : 2^maxTreeDepth < BN254_PRIME)
    (input : Var (WInputs maxTreeDepth) F) : Circuit F (Var WOutputs F) := do
  -- 1. Compute existing commitment
  let existingCommitmentHasher ← commitmentMain
    { value := input.existingValue, label := input.label,
      nullifier := input.existingNullifier, secret := input.existingSecret }
  let existingCommitment := existingCommitmentHasher.commitment
  -- 3. Verify existing commitment is in state tree
  let stateRootChecker ← merkleMain m maxTreeDepth hn
    { leaf := existingCommitment, leafIndex := input.stateIndex,
      siblings := input.stateSiblings, actualDepth := input.stateTreeDepth }
  if m.stateRootCheck then
    input.stateRoot === stateRootChecker
  -- 4. Verify label is in ASP tree
  let ASPRootChecker ← merkleMain m maxTreeDepth hn
    { leaf := if m.aspLeafIsLabel then input.label else existingCommitment, leafIndex := input.ASPIndex,
      siblings := input.ASPSiblings, actualDepth := input.ASPTreeDepth }
  if m.aspRootCheck then
    input.ASPRoot === ASPRootChecker
  -- 5. Check the withdrawn amount is valid
  let remainingValue <==
    (if m.remainingIsDifference then input.existingValue - input.withdrawnValue
     else input.existingValue + input.withdrawnValue)
  if m.remainingRange then
    let _ ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt remainingValue
  if m.withdrawnRange then
    let _ ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.withdrawnValue
  -- 6. Check existing and new nullifier don't match
  let nullifierEqualityCheck ← Circomlib.IsEqual.circuit (input.existingNullifier, input.newNullifier)
  if m.nullifierCheck then
    nullifierEqualityCheck === 0
  -- 7. Compute new commitment
  let newCommitmentHasher ← commitmentMain
    { value := if m.newValueIsRemaining then remainingValue else input.existingValue, label := input.label,
      nullifier := if m.newNullifierUsed then input.newNullifier else input.existingNullifier,
      secret := input.newSecret }
  -- 9. Square context for integrity
  let _contextSquared <== input.context * input.context
  -- 2. and 8. Output signals
  return { newCommitmentHash := newCommitmentHasher.commitment,
           existingNullifierHash :=
             if m.nullifierHashOfExisting then existingCommitmentHasher.nullifierHash
             else newCommitmentHasher.nullifierHash }

def honest : Mut := {}
def byName : String → Option Mut
  | "honest" => some {}
  | "w1" => some { nullifierCheck := false }
  | "w2" => some { remainingRange := false }
  | "w3" => some { withdrawnRange := false }
  | "w4" => some { depthCheck := false }
  | "w5" => some { stateRootCheck := false }
  | "w6" => some { aspRootCheck := false }
  | "w7" => some { aspLeafIsLabel := false }
  | "w8" => some { newValueIsRemaining := false }
  | "w9" => some { newNullifierUsed := false }
  | "w10" => some { nullifierHashOfExisting := false }
  | "w11" => some { remainingIsDifference := false }
  | "w12" => some { leafUsed := false }
  | _ => none

def depth : ℕ := 32
theorem two_pow_depth_lt : 2^depth < BN254_PRIME := by
  unfold depth BN254_PRIME BN254.scalarFieldSize; norm_num
def numInputs : ℕ := 12 + 2 * depth + 2
def inputVars : Var (WInputs depth) F := varFromOffset (WInputs depth) 0
def ops (m : Mut) : List (Operation F) := (main m depth two_pow_depth_lt inputVars).operations numInputs
def outputVars (m : Mut) : Except String (List ℕ) :=
  let o := (main m depth two_pow_depth_lt inputVars).output numInputs
  [o.newCommitmentHash, o.existingNullifierHash].mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable"

end Match.MutantsW

open Match.MutantsW in
def main (args : List String) : IO UInt32 := do
  let name := args.headD "honest"
  let dir := args.getD 1 "match/work/lean-mutants-w"
  let some m := byName name | IO.eprintln s!"unknown mutant {name}"; return 1
  IO.FS.createDirAll dir
  let outs ← IO.ofExcept (outputVars m)
  let r1cs ← IO.ofExcept (compileR1CSBin BN254_PRIME numInputs [] outs (ops m) 4)
  IO.FS.writeBinFile (dir ++ "/withdraw.r1cs") r1cs
  let wasm ← IO.ofExcept (compileModule BN254_PRIME numInputs [] outs (ops m) 4)
  IO.FS.writeBinFile (dir ++ "/withdraw.wasm") wasm
  IO.println s!"{name}: output variables {outs}; wrote {dir}/withdraw.r1cs ({r1cs.size} bytes), withdraw.wasm ({wasm.size} bytes)"
  return 0
