#!/usr/bin/env python3
"""Independent confirmation of match-mutants.py results.
 1. Determinism certificate for the honest system: from the inputs alone, forward propagation (rows with one
    unknown wire that enters linearly with a non-zero coefficient) determines EVERY wire uniquely and all rows
    hold. Hence any assignment the honest system accepts equals the honest witness for its inputs, so its
    outputs are a function of its inputs; an accepted assignment with other outputs is impossible there.
 2. For a sample of mutants, write the mutant .r1cs and the found assignment as .wtns and let snarkjs check:
    the mutant file accepts it; the honest file rejects it.
usage: match-mutants-verify.py honest.r1cs honest.wtns outdir snarkjs [sample-size] [seed]
"""
import importlib.util, os, random, struct, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('mut', os.path.join(here, 'match-mutants.py'))
mut = importlib.util.module_from_spec(sp); sp.loader.exec_module(mut)
cmp, sem, P = mut.cmp, mut.sem, mut.P
r = cmp.read_r1cs(sys.argv[1]); honest = sem.read_wtns(sys.argv[2]); out = sys.argv[3]; SJ = sys.argv[4]
n = int(sys.argv[5]) if len(sys.argv) > 5 else 12
rnd = random.Random(int(sys.argv[6]) if len(sys.argv) > 6 else 7)
os.makedirs(out, exist_ok=True)
S = mut.System(r); nfix, nout = r.nFixed, r.nPubOut
allrows = list(range(len(S.rows)))
ins = {w: honest[w] for w in range(nout + 1, nfix)}
val = mut.solve(S.rows, S.by_wire, r.nWires, ins, allrows)
det = all(v is not None for v in val) and all(mut.holds(S.rows[i], val) for i in allrows)
print('1. determinism certificate: forward propagation from the %d inputs determines all %d wires: %s; all %d rows hold: %s; equals the honest witness: %s' % (
    nfix - nout - 1, r.nWires, all(v is not None for v in val), len(allrows), all(mut.holds(S.rows[i], val) for i in allrows), val == honest))
assert det and val == honest

def write_wtns(vals, path):
    d = bytearray(open(sys.argv[2], 'rb').read())
    nsec = struct.unpack('<I', d[8:12])[0]; p = 12; secs = {}
    for _ in range(nsec):
        t, l = struct.unpack('<IQ', d[p:p+12]); secs[t] = (p + 12, l); p += 12 + l
    o, _ = secs[2]
    for i, v in enumerate(vals):
        d[o + i * 32:o + (i + 1) * 32] = v.to_bytes(32, 'little')
    open(path, 'wb').write(d)

def strip(s):
    import re
    return re.sub(r'\x1b\[[0-9;]*m', '', s)

def check(r1cs, wtns):
    p = subprocess.run([SJ, 'wtns', 'check', r1cs, wtns], capture_output=True, text=True)
    t = strip(p.stdout + p.stderr)
    return 'ACCEPTS' if 'FINISHED SUCCESSFULLY' in t else 'REJECTS'

hon_out = [honest[o] for o in range(1, nout + 1)]
print('2. sample of mutants, snarkjs wtns check (mutant file / honest file):')
bad = 0
picks = rnd.sample(allrows, n)
for i in picks:
    wires = sorted({w for lc in S.rows[i] for w in lc if w and not (nout < w < nfix)})
    active = [j for j in allrows if j != i]
    res, det_, outs, v = mut.try_mutant(S, S.rows, active, wires, honest, nfix, nout, rnd)
    m = cmp.R1CS(); m.__dict__.update({k: x for k, x in r.__dict__.items() if k != 'constraints'})
    m.constraints = [c for j, c in enumerate(r.constraints) if j != i]
    m.nLabels = m.nWires
    m.wire2label = list(range(m.nWires))
    cmp.write_r1cs(m, '%s/mut%d.r1cs' % (out, i)); write_wtns(v, '%s/mut%d.wtns' % (out, i))
    a, b = check('%s/mut%d.r1cs' % (out, i), '%s/mut%d.wtns' % (out, i)), check(sys.argv[1], '%s/mut%d.wtns' % (out, i))
    ok = res == 'FOUND' and a == 'ACCEPTS' and b == 'REJECTS' and v[nout + 1:nfix] == [honest[w] for w in range(nout + 1, nfix)] and outs != hon_out
    bad += not ok
    print('   drop row %-5d inputs equal honest: yes; outputs changed: %s; mutant file %s, honest file %s  %s' % (i, [k + 1 for k in range(nout) if outs[k] != hon_out[k]], a, b, 'ok' if ok else 'PROBLEM'))
print('   %d of %d sample mutants confirmed' % (n - bad, n))
sys.exit(1 if bad else 0)
