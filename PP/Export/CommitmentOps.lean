import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Circuit.Commitment

/-!
# Export of the CommitmentHasher copy to snarkjs files

Writes `<dir>/commitment.r1cs`, `<dir>/commitment.r1cs.json` and `<dir>/commitment.wasm` with
CLean's Circom backend (`Clean/Backends/Circom`, trusted, not verified). Nothing hand-written sits
between `PP.Commitment.main` and these files.

The executable is `PP/Export/Commitment.lean`.

Inputs are variables 0..3 in the order of `PP.Commitment.Inputs` (value, label, nullifier,
secret), named as in the Circom template. The backend makes all of them public inputs. Outputs
are listed in the order of `PP.Commitment.Outputs` (commitment, nullifierHash), so the signal
layout is outputs-first, as circom's.
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

namespace PP.Export.Commitment

def numInputs : ℕ := 4
def inputNames : List String := ["value", "label", "nullifier", "secret"]

def ops : List (Operation F) :=
  (PP.Commitment.main (varFromOffset PP.Commitment.Inputs 0)).operations numInputs

def outputExprs : List (Expression F) :=
  let o := (PP.Commitment.main (varFromOffset PP.Commitment.Inputs 0)).output numInputs
  [o.commitment, o.nullifierHash]

/-- The output variable indices; fails if an output is not a plain variable. -/
def outputVars : Except String (List ℕ) :=
  outputExprs.mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable"

end PP.Export.Commitment
