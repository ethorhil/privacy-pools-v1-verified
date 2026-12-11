import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import Clean.Circuit.WitnessGeneration
import PP.Circuit.Withdraw

/-!
# Full R1CS witness of the Withdraw copy (depth 32), in the signal order of `withdraw.r1cs`

Run: `lake env lean --run PP/Export/WithdrawWitness.lean <input.json> <out-dir> [<name>]`
where `<input.json>` has one key `in` (78 values, declaration order of `PP.Withdraw.Inputs`).
Writes `<out-dir>/<name>.json` (array of nVars decimal strings) and `<out-dir>/<name>.wtns`
(snarkjs binary witness, version 2). `<name>` defaults to `witness`.

How it works (nothing re-derived by hand):
* circuit-variable values: `FlatOperation.witgen` (CLean's own array-backed witness generation,
  proved equal to `dynamicWitnesses`) on `Operations.toFlat` of the same ops as `Export/Withdraw`;
* signal layout: `signalOfVar` of the backend's `VarMap` (same VarMap construction as
  `compileConstraints` in R1CS.lean, which is private and is copied here verbatim);
* intermediate signals (products inside asserts): the backend's own `processOps` is run to get
  the constraint list; each defining constraint `(A, B, [(k,1)])` with `k` the next unassigned
  intermediate signal is evaluated as `k := A·w * B·w` (in creation order; A,B only mention
  earlier signals). The last step is the written witness; `tools/check-witness.py` checks all
  constraints of `withdraw.r1cs.json` against it.
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

namespace PP.Export.WithdrawWitness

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

def evalLC (w : Array F) (lc : List (ℕ × F)) : F :=
  lc.foldl (fun acc (i, c) => acc + c * w[i]!) 0

/-- Full signal vector for the given inputs. -/
def fullWitness (inputs : Array F) : Except String (Array F) := do
  let outs ← outputVars
  let flatOps := Operations.toFlat ops
  -- same VarMap as R1CS.compileConstraints
  let vm := { (VarMap.init numInputs 4 BN254_PRIME) with
    numOutputs := outs.length, outputVars := outs }
  let (_, finalVarIdx, _) ← processFlatOps flatOps vm numInputs {}
  let witnessCount := finalVarIdx - numInputs
  let totalSignals := 1 + numInputs + witnessCount
  let st : FlattenState F := { nextSignal := totalSignals }
  let (allConstraints, nVars) ← processOps vm flatOps st
  let constraints := allConstraints.reverse
  -- circuit-variable values
  let vals := FlatOperation.witgen (ProverData.empty F) default flatOps inputs
  if vals.size ≠ finalVarIdx then
    throw s!"witgen produced {vals.size} variables, expected {finalVarIdx}"
  -- place into signals
  let mut w : Array F := Array.replicate nVars 0
  w := w.set! 0 1
  for v in [0:finalVarIdx] do
    w := w.set! (signalOfVar vm v) vals[v]!
  -- intermediates in creation order
  let mut next := totalSignals
  for (a, b, c) in constraints do
    match c with
    | [(k, _)] =>
      if k == next then
        w := w.set! k (evalLC w a * evalLC w b)
        next := next + 1
    | _ => pure ()
  if next ≠ nVars then
    throw s!"assigned intermediates up to {next}, nVars = {nVars}"
  return w

def natLE (n width : ℕ) : ByteArray :=
  (List.range width).foldl (fun a i => a.push (UInt8.ofNat ((n >>> (8*i)) % 256))) ByteArray.empty

def toWtns (w : Array F) : ByteArray := Id.run do
  let n8 := 32
  let sec1 := natLE n8 4 ++ natLE BN254_PRIME n8 ++ natLE w.size 4
  let sec2 := w.foldl (fun a x => a ++ natLE (FiniteField.val x) n8) ByteArray.empty
  return "wtns".toUTF8 ++ natLE 2 4 ++ natLE 2 4 ++ natLE 1 4 ++ natLE sec1.size 8 ++ sec1
    ++ natLE 2 4 ++ natLE sec2.size 8 ++ sec2

def parseNat : Lean.Json → Except String ℕ
  | .str s => match s.toNat? with
      | some n => .ok n
      | none => .error s!"bad input string {s}"
  | .num m => if m.exponent = 0 ∧ 0 ≤ m.mantissa then .ok m.mantissa.toNat
      else .error "bad input number"
  | _ => .error "bad input entry"

end PP.Export.WithdrawWitness

open PP.Export.WithdrawWitness in
def main (args : List String) : IO UInt32 := do
  match args with
  | inFile :: dir :: rest =>
    let name := rest.headD "witness"
    let txt ← IO.FS.readFile inFile
    let j ← IO.ofExcept (Lean.Json.parse txt)
    let arr ← IO.ofExcept (j.getObjVal? "in" >>= Lean.Json.getArr?)
    let mut inputs : Array F := #[]
    for x in arr do
      let n ← IO.ofExcept (parseNat x)
      if n ≥ BN254_PRIME then throw (IO.userError s!"input {n} >= p")
      inputs := inputs.push (n : F)
    if inputs.size ≠ numInputs then
      throw (IO.userError s!"expected {numInputs} inputs, got {inputs.size}")
    let w ← IO.ofExcept (fullWitness inputs)
    IO.FS.createDirAll dir
    let body := ",\n".intercalate (w.toList.map fun x => "\"" ++ toString (FiniteField.val x) ++ "\"")
    IO.FS.writeFile (dir ++ s!"/{name}.json") ("[\n" ++ body ++ "\n]\n")
    IO.FS.writeBinFile (dir ++ s!"/{name}.wtns") (toWtns w)
    IO.println s!"nVars = {w.size}; outputs (signals 1,2) = {FiniteField.val w[1]!}, {FiniteField.val w[2]!}"
    IO.println s!"wrote {dir}/{name}.json and {dir}/{name}.wtns"
    return 0
  | _ =>
    IO.eprintln "usage: WithdrawWitness.lean <input.json> <out-dir> [<name>]"
    return 1
