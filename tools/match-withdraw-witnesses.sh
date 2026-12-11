#!/usr/bin/env bash
# K matching witness pairs for Withdraw: deployed generator (theirs) and match-solve.py on the copy's r1cs (ours),
# from the same 78 input values. usage: match-withdraw-witnesses.sh <copy r1cs> <outdir> <K> [seed]
set -uo pipefail
R1CS=$1 OUT=$2 K=$3 SEED=${4:-11}
HERE=$(cd "$(dirname "$0")/.." && pwd)
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs
U=${UPSTREAM:-$HERE/upstream}/privacy-pools-core/packages/circuits
mkdir -p "$OUT"
DEPS_DIR=$HERE/match/work/deps PPCORE=$HERE/match/work/pp-core node "$HERE/tools/match-withdraw-inputs.mjs" "$OUT" "$K" "$SEED" path
for ((i=0;i<K;i++)); do
  $SJ wtns calculate "$U/build/withdraw/withdraw_js/withdraw.wasm" "$OUT/in$i.json" "$OUT/theirs$i.wtns" > /dev/null 2>&1 || { echo "deployed generator refused input $i"; continue; }
  python3 -I - "$OUT" "$i" "$HERE" <<'PY'
import importlib.util, json, sys, os
sp = importlib.util.spec_from_file_location('sem', sys.argv[3] + '/tools/match-r1cs-semantic.py')
sem = importlib.util.module_from_spec(sp); sp.loader.exec_module(sem)
w = sem.read_wtns('%s/theirs%s.wtns' % (sys.argv[1], sys.argv[2]))
json.dump({'in': [str(x) for x in w[3:81]]}, open('%s/copy_in%s.json' % (sys.argv[1], sys.argv[2]), 'w'))
PY
  python3 -I "$HERE/tools/match-solve.py" "$R1CS" "$OUT/copy_in$i.json" "$OUT/ours$i.wtns" "$OUT/theirs$i.wtns" | grep -E "every row|outputs equal" | tr '\n' ' '; echo "[input $i]"
done
