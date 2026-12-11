#!/usr/bin/env bash
# Statement assumption S7: the copy's one-input hash against the SDK's Poseidon library on 60 test inputs (edge values and seeded random).
#  (a) Lean level: `Specs.PoseidonOptimized.poseidon params_t2 #v[x]` (match/Tests/PoseidonOne.lean) against `poseidon([x])` of maci-crypto 2.5.0, the SDK's library (sdk/src/crypto.ts:2).
#  (b) the copy's constraint level: the nullifierHash output of the copy's commitment.wasm (the export of the copy; `Circomlib.Poseidon.circuit params_t2 #v[nullifier]`) with nullifier = x.
# usage: match-poseidon-one.sh <copy commitment.wasm> <outdir>      Local only.
set -uo pipefail
WASM=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); mkdir -p "$2"; OUT=$(cd "$2" && pwd)
HERE=$(cd "$(dirname "$0")/.." && pwd); export PATH=$HOME/.elan/bin:$PATH
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs
cd "$HERE"
PPCORE=$HERE/match/work/pp-core node tools/match-poseidon-one.mjs inputs "$OUT"
lake env lean --run match/Tests/PoseidonOne.lean $(cat "$OUT/xs.txt") 2>/dev/null > "$OUT/lean.txt"
echo "(a) Lean level: $(wc -l < "$OUT/lean.txt") of $(wc -l < "$OUT/sdk.txt") evaluated; lines equal to the SDK's: $(comm -12 <(sort "$OUT/lean.txt") <(sort "$OUT/sdk.txt") | wc -l); lines that differ: $(comm -3 <(sort "$OUT/lean.txt") <(sort "$OUT/sdk.txt") | wc -l)"
ok=0; bad=0
while read -r x h; do
  printf '{"value":"1","label":"2","nullifier":"%s","secret":"3"}' "$x" > "$OUT/c.json"
  $SJ wtns calculate "$WASM" "$OUT/c.json" "$OUT/c.wtns" > /dev/null 2>&1 || { echo "wasm refused x=$x"; bad=$((bad+1)); continue; }
  got=$($SJ wtns export json "$OUT/c.wtns" "$OUT/c.wjson" > /dev/null 2>&1; python3 -I -c "import json;print(json.load(open('$OUT/c.wjson'))[2])")
  [ "$got" = "$h" ] && ok=$((ok+1)) || { bad=$((bad+1)); echo "differs at x=$x: wasm $got sdk $h"; }
done < "$OUT/sdk.txt"
echo "(b) copy's commitment.wasm, nullifierHash output (wire 2) vs SDK poseidon([nullifier]): equal $ok, different $bad"
echo "control: the comparison can fail: sdk.txt with the first hash altered gives $(sed '1s/ [0-9]*$/ 1/' "$OUT/sdk.txt" | sort | comm -3 - <(sort "$OUT/lean.txt") | wc -l) differing lines against the Lean output (expected 2)"
