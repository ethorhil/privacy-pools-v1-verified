#!/usr/bin/env python3
"""Check a witness against an R1CS: every constraint (A.w)*(B.w) = (C.w) mod p.

Usage: python3 -I tools/check-witness.py <x.r1cs.json> <witness.json> [--tamper IDX]
  --tamper IDX  add 1 to signal IDX first (the check is expected to fail)
Witness: JSON array of decimal strings (all nVars signals, signal 0 = 1).
Exit status 0 iff all constraints hold (and the header sizes agree).
Stdlib only.
"""
import json, sys

def main(argv):
    if len(argv) < 3:
        print(__doc__); return 2
    r1cs = json.load(open(argv[1]))
    w = [int(x) for x in json.load(open(argv[2]))]
    p = int(r1cs["prime"])
    if "--tamper" in argv:
        i = int(argv[argv.index("--tamper") + 1])
        w[i] = (w[i] + 1) % p
        print(f"tampered signal {i}")
    ok = True
    if len(w) != r1cs["nVars"]:
        print(f"size mismatch: witness {len(w)} vs nVars {r1cs['nVars']}"); ok = False
    if w[0] != 1:
        print("signal 0 is not 1"); ok = False
    if any(not (0 <= x < p) for x in w):
        print("a witness value is out of range [0,p)"); ok = False
    cons = r1cs["constraints"]
    if len(cons) != r1cs["nConstraints"]:
        print("nConstraints mismatch"); ok = False
    def ev(lc):
        return sum(int(c) * w[int(i)] for i, c in lc.items()) % p
    good = 0
    bad = []
    for n, (a, b, c) in enumerate(cons):
        if ev(a) * ev(b) % p == ev(c):
            good += 1
        else:
            bad.append(n)
    print(f"constraints satisfied: {good} / {len(cons)}; nVars = {len(w)}")
    if bad:
        print(f"first failing constraints: {bad[:10]}")
    return 0 if ok and not bad else 1

sys.exit(main(sys.argv))
