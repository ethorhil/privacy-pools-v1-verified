import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Export.WithdrawOps

/-! Executable: writes the snarkjs files for the definitions in `PP/Export/WithdrawOps.lean`. -/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

open PP.Export.Withdraw in
def main (args : List String) : IO UInt32 := do
  let dir := args.headD "build-artifacts/withdraw"
  IO.FS.createDirAll dir
  let outs ← IO.ofExcept outputVars
  IO.println s!"{numInputs} inputs at variables 0..{numInputs - 1}; output variables {outs}"
  let r1cs ← IO.ofExcept (compileR1CSBin BN254_PRIME numInputs [] outs ops 4)
  IO.FS.writeBinFile (dir ++ "/withdraw.r1cs") r1cs
  let json ← IO.ofExcept (compileR1CS BN254_PRIME numInputs [] outs ops 4)
  IO.FS.writeFile (dir ++ "/withdraw.r1cs.json") json
  let wasm ← IO.ofExcept (compileModule BN254_PRIME numInputs [] outs ops 4)
  IO.FS.writeBinFile (dir ++ "/withdraw.wasm") wasm
  IO.println s!"wrote {dir}/withdraw.r1cs ({r1cs.size} bytes), withdraw.r1cs.json, withdraw.wasm ({wasm.size} bytes)"
  return 0
