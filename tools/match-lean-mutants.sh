#!/usr/bin/env bash
# Lean-copy mutants of the commitment circuit: for each exported mutant, an input the mutant accepts
# whose public values violate the statement (C1 or C2 of statement/PPStatement/Commitment.lean).
# usage: match-lean-mutants.sh <honest-copy-dir with commitment.r1cs/.wasm> <mutants-dir with honest m1..m6> <inputs-dir with in0..in2.json>
# Needs match/work/deps (snarkjs 0.7.5), match/work/pp-core (maci-crypto), match/work/ptau (test setup). Local only.
set -uo pipefail
COPY=$(cd "$1" && pwd); MUT=$(cd "$2" && pwd); INS=$(cd "$3" && pwd)
HERE=$(cd "$(dirname "$0")/.." && pwd)
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs
PTAU=$HERE/match/work/ptau/powersOfTau28_hez_final_16.ptau
W=$HERE/match/work/lean-mutants-run; mkdir -p "$W"
strip() { sed 's/\x1b\[[0-9;]*m//g'; }
echo "statement: statement/PPStatement/Commitment.lean: C1 commitmentHash = h3(value,label,h2(nullifier,secret)); C2 nullifierHash = h1(nullifier); h1,h2,h3 = Poseidon on 1,2,3 inputs"
echo "honest export (from match/Mutants/Commitment.lean 'honest') identical to the export of the copy: r1cs $(cmp -s "$MUT/honest/commitment.r1cs" "$COPY/commitment.r1cs" && echo yes || echo NO), wasm $(cmp -s "$MUT/honest/commitment.wasm" "$COPY/commitment.wasm" && echo yes || echo NO)"
for i in 0 1 2; do PPCORE=$HERE/match/work/pp-core node "$HERE/tools/match-statement-oracle.mjs" "$INS/in$i.json" > "$W/req$i.json"; done
for m in honest m1 m2 m3 m4 m5 m6; do
  R=$MUT/$m/commitment.r1cs; Wm=$MUT/$m/commitment.wasm
  info=$($SJ r1cs info "$R" 2>&1 | strip | grep -E "Constraints|Wires" | awk -F': ' '{printf "%s ", $NF}')
  echo; echo "== $m: wires/constraints $info"
  viol=0; acc=0
  for i in 0 1 2; do
    $SJ wtns calculate "$Wm" "$INS/in$i.json" "$W/$m-$i.wtns" > /dev/null 2>&1 || { echo "   input $i: the mutant's witness generator refused"; continue; }
    chk=$($SJ wtns check "$R" "$W/$m-$i.wtns" 2>&1 | strip | tail -1)
    hchk=$($SJ wtns check "$COPY/commitment.r1cs" "$W/$m-$i.wtns" 2>&1 | strip | tail -1)
    IFS='|' read -r okin c1 c2 cs ns <<< "$(python3 -I "$HERE/tools/match-lean-mutants-check.py" "$W/$m-$i.wtns" "$W/req$i.json" "$INS/in$i.json")"
    echo "   input $i: mutant file $( [[ "$chk" == *"FINISHED SUCCESSFULLY"* ]] && echo ACCEPTS || echo rejects ); honest copy file $( [[ "$hchk" == *"FINISHED SUCCESSFULLY"* ]] && echo accepts || echo REJECTS ) the same assignment; inputs as given: $okin; violates: C1=$c1 C2=$c2; outputs commitment=$cs.. nullifierHash=$ns.."
  done
done
echo; echo "requirements for the three inputs (statement side): $(for i in 0 1 2; do python3 -I -c "import json;d=json.load(open('$W/req$i.json'));print('input $i commitmentHash=%s.. nullifierHash=%s..'%(d['commitmentHash'][:12],d['nullifierHash'][:12]),end='; ')"; done)"
