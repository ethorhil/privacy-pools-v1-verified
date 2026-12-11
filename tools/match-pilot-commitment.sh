#!/usr/bin/env bash
# Commitment comparison: the copy's commitment.r1cs (the export of the copy) against the deployed one.
# usage: match-pilot-commitment.sh <copy-dir with commitment.r1cs and commitment.wasm>   (local files only)
# output on stdout; scratch files in match/work/pilot
set -uo pipefail
COPY=$(cd "$1" && pwd)
HERE=$(cd "$(dirname "$0")/.." && pwd)
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs
U=${UPSTREAM:-$HERE/upstream}/privacy-pools-core/packages/circuits
B=$U/build/commitment
D=$HERE/match/work/pilot; mkdir -p "$D"
strip() { sed 's/\x1b\[[0-9;]*m//g'; }
echo "copy files: $(shasum -a 256 "$COPY/commitment.r1cs" | cut -c1-16)... commitment.r1cs, $(shasum -a 256 "$COPY/commitment.wasm" | cut -c1-16)... commitment.wasm"
echo "deployed:   $(shasum -a 256 "$B/commitment.r1cs" | cut -c1-16)... commitment.r1cs"
echo; echo "######## 1. strict comparison, then comparison after the O1-style reduction of both files"
python3 -I "$HERE/tools/match-r1cs-pilot.py" "$COPY/commitment.r1cs" "$B/commitment.r1cs" --sym-b "$B/commitment.sym" | cut -c1-260
echo; echo "######## 2. honest witnesses from both generators for 3 random inputs (each checked by snarkjs against its own r1cs)"
python3 -I - "$D" <<'PY'
import json, random, sys
r = random.Random(20261121)
P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
for i in range(3):
    json.dump({k: str(r.randrange(P)) for k in ['value', 'label', 'nullifier', 'secret']}, open('%s/in%d.json' % (sys.argv[1], i), 'w'))
PY
for i in 0 1 2; do
  $SJ wtns calculate "$B/commitment_js/commitment.wasm" "$D/in$i.json" "$D/theirs$i.wtns" > /dev/null 2>&1
  $SJ wtns calculate "$COPY/commitment.wasm" "$D/in$i.json" "$D/ours$i.wtns" > /dev/null 2>&1
  echo "input $i: deployed: $($SJ wtns check "$B/commitment.r1cs" "$D/theirs$i.wtns" 2>&1 | strip | tail -1 | cut -c1-80)"
  echo "         copy:     $($SJ wtns check "$COPY/commitment.r1cs" "$D/ours$i.wtns" 2>&1 | strip | tail -1 | cut -c1-80)"
done
echo; echo "######## 3. semantic comparison (equivalence up to helper wires)"
python3 -I "$HERE/tools/match-r1cs-semantic.py" "$COPY/commitment.r1cs" "$B/commitment.r1cs" \
  --wit-a "$D"/ours0.wtns "$D"/ours1.wtns "$D"/ours2.wtns --wit-b "$D"/theirs0.wtns "$D"/theirs1.wtns "$D"/theirs2.wtns | cut -c1-260
echo; echo "######## 4. the deployed wire vector built from the COPY's witness, then proof under the deployed final key"
python3 -I "$HERE/tools/match-pilot-ourwitness.py" "$COPY/commitment.r1cs" "$B/commitment.r1cs" "$D/projected0.wtns" --wit-a "$D"/ours0.wtns "$D"/ours1.wtns "$D"/ours2.wtns --wit-b "$D"/theirs0.wtns "$D"/theirs1.wtns "$D"/theirs2.wtns
$SJ groth16 prove "$U/trusted-setup/final-keys/commitment.zkey" "$D/projected0.wtns" "$D/projected_proof.json" "$D/projected_public.json" > /dev/null 2>&1 && echo "proof produced with final-keys/commitment.zkey"
echo "verify with final-keys/commitment.vkey: $($SJ groth16 verify "$U/trusted-setup/final-keys/commitment.vkey" "$D/projected_public.json" "$D/projected_proof.json" 2>&1 | strip | tail -1)"
echo "the copy's own 2202-entry witness against the deployed key (expected to fail, wrong size): $($SJ groth16 prove "$U/trusted-setup/final-keys/commitment.zkey" "$D/ours0.wtns" "$D/x.json" "$D/y.json" 2>&1 | strip | grep -i -m1 error | cut -c1-120)"
