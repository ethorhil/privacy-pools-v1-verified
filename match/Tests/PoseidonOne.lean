import Clean.Circomlib.Poseidon

/-!
# The copy's one-input hash, evaluated

`Specs.PoseidonOptimized.poseidon params_t2 #v[x]` is what `PP.Commitment.main`'s nullifier hash and `PP.Withdraw.Spec` use for one input
(`Circomlib.Poseidon.circuit params_t2`). This script evaluates it on the inputs given as arguments and prints the decimal results, one per line,
to be compared with the SDK's `poseidon([x])` (`maci-crypto` 2.5.0, `sdk/src/crypto.ts:55,107`) by `tools/match-poseidon-one.sh`.
Run: `lake env lean --run match/Tests/PoseidonOne.lean <x1> <x2> ...`.
-/

open Specs.Poseidon (F)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)

def main (args : List String) : IO UInt32 := do
  for a in args do
    let x : F := (a.toNat! : F)
    IO.println s!"{a} {(poseidon params_t2 #v[x]).val}"
  return 0
