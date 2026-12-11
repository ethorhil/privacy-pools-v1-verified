import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Circuit.Withdraw

/-!
# Export of the Withdraw copy at the deployed depth 32 to snarkjs files

Writes `<dir>/withdraw.r1cs`, `<dir>/withdraw.r1cs.json` and `<dir>/withdraw.wasm` with CLean's
Circom backend (trusted, not verified). Nothing hand-written sits between `PP.Withdraw.main 32`
and these files.

The executable is `PP/Export/Withdraw.lean` (`lake env lean --run PP/Export/Withdraw.lean <dir>`).

Inputs are laid out in the order of `PP.Withdraw.Inputs` (the Circom declaration order); an array
input `xs[32]` takes 32 consecutive variables. Input names are not passed (the backend wants one
name per field element), so the module accepts one JSON key holding all values in this order. The
backend makes every input public. Outputs follow `PP.Withdraw.Outputs` (newCommitmentHash,
existingNullifierHash), outputs-first as in circom.
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

namespace PP.Export.Withdraw

def depth : ℕ := 32

theorem two_pow_depth_lt : 2^depth < BN254_PRIME := by
  unfold depth BN254_PRIME BN254.scalarFieldSize; norm_num

def numInputs : ℕ := 12 + 2 * depth + 2

def inputVars : Var (PP.Withdraw.Inputs depth) F := varFromOffset (PP.Withdraw.Inputs depth) 0

def ops : List (Operation F) :=
  (PP.Withdraw.main depth two_pow_depth_lt inputVars).operations numInputs

def outputExprs : List (Expression F) :=
  let o := (PP.Withdraw.main depth two_pow_depth_lt inputVars).output numInputs
  [o.newCommitmentHash, o.existingNullifierHash]

def outputVars : Except String (List ℕ) :=
  outputExprs.mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable"

end PP.Export.Withdraw
