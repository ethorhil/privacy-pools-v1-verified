#!/usr/bin/env bash
# M1: compare every rebuild in match/work/rebuild/* byte for byte with the committed build files.
# usage: match-m1-compare.sh > match/results/m1-compare.txt
HERE=$(cd "$(dirname "$0")/.." && pwd)
W=$HERE/match/work
U=${UPSTREAM:-$HERE/upstream}/privacy-pools-core/packages/circuits/build
echo "committed files: $(cd "$U/.." && git -C ../.. rev-parse HEAD 2>/dev/null || true) packages/circuits/build"
for c in commitment withdraw; do
  echo "committed $c.r1cs sha256 $(shasum -a 256 "$U/$c/$c.r1cs" | cut -d' ' -f1)"
  echo "committed $c.wasm sha256 $(shasum -a 256 "$U/$c/${c}_js/$c.wasm" | cut -d' ' -f1)"
done
for d in "$W"/rebuild/*/; do
  for c in commitment withdraw; do
    out=""
    for pair in "r1cs:$c/$c.r1cs:$U/$c/$c.r1cs" "sym:$c/$c.sym:$U/$c/$c.sym" "wasm:$c/${c}_js/$c.wasm:$U/$c/${c}_js/$c.wasm"; do
      IFS=: read k mine theirs <<<"$pair"
      if cmp -s "$d$mine" "$theirs"; then out="$out $k=IDENTICAL"; else out="$out $k=differs($(wc -c <"$d$mine")B vs $(wc -c <"$theirs")B)"; fi
    done
    echo "$(basename "$d") $c:$out"
  done
done
