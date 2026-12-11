#!/usr/bin/env bash
# Lean-copy mutants of the Withdraw copy: for each exported mutant, an input the mutant accepts whose public values and
# private values violate a clause of the statement (W1..W5 of PPStatement/Withdraw.lean in statement/).
# usage: match-lean-mutants-withdraw.sh <copy r1cs> <mutants dir with honest w1..w12 (each withdraw.r1cs)> <outdir>
# Needs match/work/deps (snarkjs 0.7.5) and match/work/pp-core (maci-crypto). Local only. Witnesses by tools/match-solve.py (a solver over the r1cs).
set -uo pipefail
COPY=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); MUT=$(cd "$2" && pwd); OUT=$3; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
HERE=$(cd "$(dirname "$0")/.." && pwd)
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs
strip() { sed 's/\x1b\[[0-9;]*m//g'; }
export PPCORE=$HERE/match/work/pp-core
echo "honest export (from match/Mutants/Withdraw.lean 'honest') identical to the export of the copy: r1cs $(cmp -s "$MUT/honest/withdraw.r1cs" "$COPY" && echo yes || echo NO)"
for m in honest w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12; do
  R=$MUT/$m/withdraw.r1cs
  info=$($SJ r1cs info "$R" 2>&1 | strip | grep -E "Constraints|Wires" | awk -F': ' '{printf "%s ", $NF}')
  echo; echo "== $m: wires/constraints $info"
  for seed in 1 2; do
    node "$HERE/tools/match-withdraw-attacks.mjs" gen $m $seed "$OUT/$m-in$seed.json"
    sm=$(python3 -I "$HERE/tools/match-solve.py" "$R" "$OUT/$m-in$seed.json" "$OUT/$m-$seed.wtns" 2>&1 | grep -E "every row" | head -1)
    if [[ "$sm" != *yes* ]]; then echo "   seed $seed: the solver finds no assignment for the mutant: $sm"; continue; fi
    chk=$($SJ wtns check "$R" "$OUT/$m-$seed.wtns" 2>&1 | strip | tail -1)
    python3 -I - "$OUT/$m-$seed.wtns" "$OUT/$m-in$seed.json" "$OUT/$m-asg$seed.json" "$HERE" <<'PY'
import importlib.util, json, sys
sp = importlib.util.spec_from_file_location('sem', sys.argv[4] + '/tools/match-r1cs-semantic.py')
sem = importlib.util.module_from_spec(sp); sp.loader.exec_module(sem)
w = sem.read_wtns(sys.argv[1]); ins = json.load(open(sys.argv[2]))['in']
assert [str(x) for x in w[3:81]] == ins
json.dump({'in': ins, 'out': [str(w[1]), str(w[2])]}, open(sys.argv[3], 'w'))
PY
    viol=$(node "$HERE/tools/match-withdraw-attacks.mjs" check "$OUT/$m-asg$seed.json")
    hs=$(python3 -I "$HERE/tools/match-solve.py" "$COPY" "$OUT/$m-in$seed.json" "$OUT/$m-copy$seed.wtns" 2>&1 | grep -E "every row" | head -1)
    echo "   seed $seed: mutant file $( [[ "$chk" == *"FINISHED SUCCESSFULLY"* ]] && echo ACCEPTS || echo rejects ) the assignment; statement clauses violated: $viol; copy's file, solver: ${hs:-no output}"
  done
done
