#!/usr/bin/env bash
# on the DEPLOYED withdraw files, which values of stateTreeDepth / ASPTreeDepth are accepted? Otherwise honest inputs (the base input of
# match/work/wpilot/in0.json with the depth replaced). Per case: (1) the deployed generator (withdraw.wasm); (2) the hinted solver tools/match-solve.py on the deployed
# build/withdraw.r1cs and on the copy's r1cs, each checked against every row; (3) for accepted cases: a Groth16 proof with final-keys/withdraw.zkey, verified with
# final-keys/withdraw.vkey and by the DEPLOYED verifier's verifyProof (read-only eth_call).
# usage: match-depth-check.sh <base.json> <copy r1cs> <outdir>. Local files plus read-only eth_call.
set -uo pipefail
BASE=$1; COPY=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); mkdir -p "$3"; OUT=$(cd "$3" && pwd)
HERE=$(cd "$(dirname "$0")/.." && pwd)
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs; U=${UPSTREAM:-$HERE/upstream}/privacy-pools-core/packages/circuits
strip() { sed 's/\x1b\[[0-9;]*m//g'; }
export DEPS_DIR=$HERE/match/work/deps
python3 -I "$HERE/tools/match-depth-check.py" "$BASE" "$OUT"
printf '%-16s %-12s %-12s %-12s %-9s %-9s %-9s\n' case generator "deployed-r1cs" "copy-r1cs" "snarkjs" "deployed" "on-chain"
printf '%-16s %-12s %-12s %-12s %-9s %-9s %-9s\n' "" "(wasm)" "(solver)" "(solver)" "verify" "verifyProof" ""
while read -r c; do
  g=refused; $SJ wtns calculate "$U/build/withdraw/withdraw_js/withdraw.wasm" "$OUT/$c.json" "$OUT/$c.wtns" > /dev/null 2>&1 && g=accepted
  sd=$(python3 -I "$HERE/tools/match-solve.py" "$U/build/withdraw/withdraw.r1cs" "$OUT/$c.in.json" "$OUT/$c.solved.wtns" 2>&1 | grep "every row" | head -1)
  sc=$(python3 -I "$HERE/tools/match-solve.py" "$COPY" "$OUT/$c.in.json" "$OUT/$c.copy.wtns" 2>&1 | grep "every row" | head -1)
  [[ "$sd" == *yes* ]] && sd=accepted || sd=none; [[ "$sc" == *yes* ]] && sc=accepted || sc=none
  v="-"; o="-"; ch="-"
  if [ "$g" = accepted ]; then
    $SJ groth16 prove "$U/trusted-setup/final-keys/withdraw.zkey" "$OUT/$c.wtns" "$OUT/$c.proof.json" "$OUT/$c.public.json" > /dev/null 2>&1
    [[ "$($SJ groth16 verify "$U/trusted-setup/final-keys/withdraw.vkey" "$OUT/$c.public.json" "$OUT/$c.proof.json" 2>&1 | strip | tail -1)" == *OK* ]] && v=OK || v=INVALID
    o=$(node "$HERE/tools/match-verify-deployed.mjs" "$OUT/$c.proof.json" "$OUT/$c.public.json" 2>&1 | tail -1)
  fi
  printf '%-16s %-12s %-12s %-12s %-9s %-9s\n' "$c" "$g" "$sd" "$sc" "$v" "$o"
done < "$OUT/cases.txt"
