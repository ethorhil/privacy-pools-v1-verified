#!/usr/bin/env python3
"""M4, semantic mode: are two .r1cs files equivalent up to helper wires and the way relations are written?

Meaning of the verdict "EQUIVALENT UP TO HELPER WIRES" (every part is checked exactly by this program):
  1. Both files are reduced the same way (as circom --O1 does: x = y merges, x = k substitutes, linear rows rewritten as
     0*0 = L; see match-r1cs-pilot.py). Interface wires (constant, outputs, inputs) are identified by id.
  2. A set of "common" internal wires and a bijection between them are PROPOSED by honest witnesses of both files (K inputs,
     the i-th witness of each file from the same inputs): wires with equal value vectors; then, among the rest, wires whose
     value vectors are proportional (v_A = lam * v_B, lam constant: lam is then applied to every use of that wire of file 1);
     wires tied by value (same value in every witness) are paired by search over the pairings. The proposal is untrusted.
  3. Wires of either file without a counterpart are "helpers". The linear rows of each file are brought to reduced row
     echelon form over the common wires with the helpers as the leading columns, in one common column order. Required:
     every helper is determined (it is a pivot and its row mentions no other helper), and the rows that involve only common
     wires and the constant are the same in both files (same linear space over the common wires).
  4. Every quadratic row (A and B both non-constant) has its A, B and C sides reduced modulo that basis (so helpers are
     replaced by their definitions and the representation of the linear space does not matter). Required: no helper is left,
     and the quadratic rows of file 1, renamed, equal those of file 2 as a multiset (swap of A and B and one scale factor
     per side allowed, as in match-r1cs-compare.py).
Then the two systems accept exactly the same assignments of the common wires (which include the outputs and all inputs),
and each such assignment extends in exactly one way to the helper wires of each file. This is NOT the same as an identical
file: the two proving keys differ. 
Limits: the proposal in step 2 depends on the witnesses (too few witnesses leave wires tied; a wire that is a function of
the inputs but always equal to another one cannot be told apart by value); a failure is then reported as DIFFERENT although
the systems might be equivalent. A verdict of EQUIVALENT does not depend on the witnesses, only on the exact checks.

usage: match-r1cs-semantic.py A.r1cs B.r1cs --wit-a a1.wtns [a2.wtns ..] --wit-b b1.wtns [b2.wtns ..]
(the i-th witness of A and of B must come from the same inputs)
exit: 0 equivalent, 1 different, 2 error
"""
import importlib.util
import os
import struct
import sys
from collections import Counter, defaultdict

here = os.path.dirname(os.path.abspath(__file__))


def load(name, fn):
    sp = importlib.util.spec_from_file_location(name, os.path.join(here, fn))
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


pilot = load('pilot', 'match-r1cs-pilot.py')
cmp = pilot.cmp
P = cmp.P


def read_wtns(path):
    d = open(path, 'rb').read()
    assert d[:4] == b'wtns'
    n = struct.unpack('<I', d[8:12])[0]
    p = 12
    secs = {}
    for _ in range(n):
        t, l = struct.unpack('<IQ', d[p:p + 12])
        secs[t] = (p + 12, l)
        p += 12 + l
    o, _ = secs[1]
    n8 = struct.unpack('<I', d[o:o + 4])[0]
    nw = struct.unpack('<I', d[o + 4 + n8:o + 8 + n8])[0]
    o, _ = secs[2]
    return [int.from_bytes(d[o + i * n8:o + (i + 1) * n8], 'little') for i in range(nw)]


def satisfies(r, w):
    ev = lambda lc: sum(c * w[i] for i, c in lc) % P
    for k, (a, b, c) in enumerate(r.constraints):
        if ev(a) * ev(b) % P != ev(c):
            return k
    return None


def rref(rows, order):
    """Reduced row echelon form. rows: list of dict col->coef; order: dict col -> position (leftmost = pivot).
    Returns dict pivot_col -> row (pivot coefficient 1; pivot columns occur only in their own row).
    Uses an inverted index so that adding a pivot touches only the pivot rows that contain its column."""
    piv = {}
    inv = defaultdict(set)  # column -> set of pivot columns whose row contains it
    for row in rows:
        row = dict(row)
        for c in [c for c in row if c in piv]:
            f = row.get(c)
            if not f:
                continue
            for k, v in piv[c].items():
                nv = (row.get(k, 0) - f * v) % P
                if nv:
                    row[k] = nv
                else:
                    row.pop(k, None)
        if not row:
            continue
        pc = min(row, key=lambda c: order[c])
        inx = pow(row[pc], -1, P)
        row = {k: v * inx % P for k, v in row.items()}
        for c2 in list(inv.get(pc, ())):
            r2 = piv[c2]
            f = r2[pc]
            for k, v in row.items():
                nv = (r2.get(k, 0) - f * v) % P
                if nv:
                    if k not in r2:
                        inv[k].add(c2)
                    r2[k] = nv
                else:
                    if k in r2:
                        inv[k].discard(c2)
                    r2.pop(k, None)
        piv[pc] = row
        for k in row:
            inv[k].add(pc)
    return piv


def eliminate(rows, elim):
    """Sparse Gaussian elimination of the columns in `elim` from linear rows (dicts col->coef).
    Returns (defs, residual): defs[z] = row with z coefficient 1 and only non-eliminated columns (and free
    eliminable columns) otherwise, meaning z + sum(row others) = 0; residual = rows without any pivot column.
    Columns of `elim` that no row can pivot on are left alone (free)."""
    rows = [dict(r) for r in rows]
    alive = set(range(len(rows)))
    colrows = defaultdict(set)
    for i, r in enumerate(rows):
        for c in r:
            if c in elim:
                colrows[c].add(i)
    order = sorted(colrows, key=lambda c: (len(colrows[c]), c))
    defs, seq = {}, []
    for z in order:
        rs = colrows.get(z)
        if not rs:
            continue
        pi = min(rs, key=lambda i: (len(rows[i]), i))
        prow = rows[pi]
        inx = pow(prow[z], -1, P)
        prow = {k: v * inx % P for k, v in prow.items()}
        alive.discard(pi)
        for c in rows[pi]:
            if c in elim:
                colrows[c].discard(pi)
        for i in list(rs):
            f = rows[i][z]
            for k, v in prow.items():
                nv = (rows[i].get(k, 0) - f * v) % P
                if nv:
                    if k not in rows[i] and k in elim:
                        colrows[k].add(i)
                    rows[i][k] = nv
                else:
                    if k in rows[i] and k in elim:
                        colrows[k].discard(i)
                    rows[i].pop(k, None)
        defs[z] = prow
        seq.append(z)
        rows[pi] = {}
    for z in reversed(seq):  # back-substitute later pivots
        row = defs[z]
        for z2 in [c for c in row if c != z and c in defs]:
            f = row.pop(z2)
            for k, v in defs[z2].items():
                if k == z2:
                    continue
                nv = (row.get(k, 0) - f * v) % P
                if nv:
                    row[k] = nv
                else:
                    row.pop(k, None)
    residual = [rows[i] for i in sorted(alive) if rows[i]]
    return defs, residual


def canonical(x):
    """Rewrite a reduced system over its anchors. Anchors: interface wires and every wire in an A or B side of a
    quadratic row. Every other wire that occurs in a linear row is eliminated; quadratic C sides are rewritten with
    the definitions; the linear rows become the residual rows. The wires and their ids are those of x."""
    nfix = x.nFixed
    def is_quad(c):
        return any(w for w, _ in c[0]) and any(w for w, _ in c[1])
    quad = [c for c in x.constraints if is_quad(c)]
    lin = [dict(c[2]) for c in x.constraints if not is_quad(c)]
    anchors = {w for c in quad for lc in c[:2] for w, _ in lc}
    elim = {w for r in lin for w in r if w >= nfix and w not in anchors}
    defs, residual = eliminate(lin, elim)
    newq = []
    for A, B, C in quad:
        d = {}
        for w, c in C:
            if w in defs:
                for k, v in defs[w].items():
                    if k != w:
                        d[k] = (d.get(k, 0) - c * v) % P
            else:
                d[w] = (d.get(w, 0) + c) % P
        newq.append((list(A), list(B), [(w, c) for w, c in d.items() if c]))
    y = cmp.R1CS()
    y.__dict__.update({k: v for k, v in x.__dict__.items() if k != 'constraints'})
    y.constraints = newq + [([], [], list(r.items())) for r in residual]
    y.eliminated = len(defs)
    return y


def show(lc, rname=None):
    return ' + '.join('%s*w%d' % (v if v < P // 2 else v - P, w) for w, v in sorted(lc.items(), key=lambda t: t[0]))[:240]


def analyse(ra, rb, wa, wb, verbose=True, ctx=None):
    say = print if verbose else (lambda *a, **k: None)
    if (ra.nPubOut, ra.nPubIn + ra.nPrvIn) != (rb.nPubOut, rb.nPubIn + rb.nPrvIn):
        say('FIRST DIFFERENCE: interface sizes differ: outputs %d/%d, inputs %d/%d' % (ra.nPubOut, rb.nPubOut, ra.nPubIn + ra.nPrvIn, rb.nPubIn + rb.nPrvIn))
        return 'different'
    nfix = ra.nFixed
    for nm, r, ws in (('file 1', ra, wa), ('file 2', rb, wb)):
        for i, w in enumerate(ws):
            bad = satisfies(r, w)
            if bad is not None:
                say('ERROR: witness %d does not satisfy %s (row %d); nothing to compare' % (i, nm, bad))
                return 'error'
    for i in range(len(wa)):
        if wa[i][:nfix] != wb[i][:nfix]:
            say('FIRST DIFFERENCE: witness %d: interface wire values differ between the files' % i)
            return 'different'
    xa, sa = pilot.reduce_o1(ra)
    xb, sb = pilot.reduce_o1(rb)
    say('reduction file 1: ' + ', '.join('%s %d' % kv for kv in sa.items()))
    say('reduction file 2: ' + ', '.join('%s %d' % kv for kv in sb.items()))
    # 2. proposal of common wires by value vectors
    def used_of(x):
        return {w for c in x.constraints for lc in c for w, _ in lc if w >= nfix}
    usedA, usedB = used_of(xa), used_of(xb)
    def vecs(x, ws, used):
        d = defaultdict(list)
        for nw, orig in x.src.items():
            if nw in used:
                d[tuple(w[orig] for w in ws)].append(nw)
        return d
    va, vb = vecs(xa, wa, usedA), vecs(xb, wb, usedB)
    pi = {}
    ambiguous = 0
    for v, la in va.items():
        lb = vb.get(v)
        if lb is None:
            continue
        if len(la) == 1 and len(lb) == 1:
            pi[la[0]] = lb[0]
        else:
            ambiguous += len(la)
    # stage 2: among the wires left over, match those whose value vectors are proportional (v_A = lam * v_B for one
    # constant lam, e.g. an inverse written with the opposite sign). lam is applied wherever a wire of file 1 is translated.
    lam = {}
    def normalised(vec):
        i0 = next((i for i, x in enumerate(vec) if x), None)
        if i0 is None:
            return None, 1
        inv0 = pow(vec[i0], -1, P)
        return tuple(x * inv0 % P for x in vec), vec[i0]
    leftA = [w for w in usedA if w not in pi and w >= nfix]
    matchedB = set(pi.values())
    leftB = [w for w in usedB if w not in matchedB and w >= nfix]
    na_, nb_ = defaultdict(list), defaultdict(list)
    for w in leftA:
        k, sc = normalised(tuple(x[xa.src[w]] for x in wa))
        if k is not None:
            na_[k].append((w, sc))
    for w in leftB:
        k, sc = normalised(tuple(x[xb.src[w]] for x in wb))
        if k is not None:
            nb_[k].append((w, sc))
    for k, la in na_.items():
        lb = nb_.get(k)
        if lb and len(la) == 1 and len(lb) == 1:
            (a_, sa_), (b_, sb_) = la[0], lb[0]
            pi[a_] = b_
            lam[a_] = sa_ * pow(sb_, -1, P) % P
    n_scaled = sum(1 for a_ in lam if lam[a_] != 1)
    if lam:
        say('wires matched up to a constant factor (not equal in value): %d' % n_scaled)
    # wires whose value vectors coincide with other wires (e.g. two hashers fed the same input): pair them by
    # structure. Strict colour refinement of the A/B skeleton of the quadratic rows, seeded with the unique matches
    # and the value classes; only singletons after refinement are added. The exact checks below decide anyway.
    amb = [(la, vb[v], v) for v, la in va.items() if v in vb and len(la) == len(vb[v]) and len(la) > 1]
    n_amb = sum(len(a) for a, _, _ in amb)
    if amb:
        def skeleton(x, seeds):
            sk = cmp.R1CS()
            sk.__dict__.update({k: v for k, v in x.__dict__.items() if k not in ('constraints', 'src', 'alias', 'inline_log')})
            sk.constraints = [(c[0], c[1], []) for c in x.constraints if any(w for w, _ in c[0]) and any(w for w, _ in c[1])]
            return cmp.Side(sk, seeds)
        sa, sb = {}, {}
        for k, (x, y) in enumerate(pi.items()):
            sa[x] = sb[y] = hash(('m', k))
        for a_, b_, v in amb:
            for w in a_:
                sa[w] = hash(('v', hash(v)))
            for w in b_:
                sb[w] = hash(('v', hash(v)))
        A_, B_ = skeleton(xa, sa), skeleton(xb, sb)
        st_, _ = cmp.refine_pair(A_, B_)
        if st_ == 'equal':
            ga, gb = defaultdict(list), defaultdict(list)
            for a_, b_, v in amb:
                for w in a_:
                    ga[A_.wcol[w]].append(w)
                for w in b_:
                    gb[B_.wcol[w]].append(w)
            for c_, xs in ga.items():
                if len(xs) == 1 and len(gb.get(c_, [])) == 1:
                    pi[xs[0]] = gb[c_][0]
        say('wires tied by value: %d; paired by structure: %d' % (n_amb, sum(1 for a_, b_, v in amb for w in a_ if w in pi)))
    def finish(pi, say):
        commonA = set(pi)
        commonB = set(pi.values())
        exA = sorted(w for w in usedA if w not in commonA)
        exB = sorted(w for w in usedB if w not in commonB)
        say('common internal wires proposed by value: %d; only in file 1 (helpers): %d; only in file 2: %d; ambiguous by value: %d' % (len(pi), len(exA), len(exB), ambiguous))
        full = dict(pi)
        # 3. quadratic rows
        def is_quad(c):
            return any(w for w, _ in c[0]) and any(w for w, _ in c[1])
        qa = [c for c in xa.constraints if is_quad(c)]
        qb = [c for c in xb.constraints if is_quad(c)]
        exa_set, exb_set = set(exA), set(exB)
        # 4 and 5. linear rows with helper wires eliminated
        def project(x, helpers, toB, lamx):
            rows = [dict(c[2]) for c in x.constraints if not is_quad(c)]
            # columns: helpers first (by id), then common/interface in file-2 numbering, constant last
            def col(w):
                if w == 0:
                    return ('z', 0)
                if w < nfix:
                    return ('c', w)
                if w in helpers:
                    return ('h', w)
                return ('c', toB(w))
            crow = []
            for r in rows:
                d = {}
                for w, v in r.items():
                    k = col(w)
                    if k[0] == 'c' and w >= nfix:
                        v = v * lamx.get(w, 1) % P
                    d[k] = (d.get(k, 0) + v) % P
                crow.append({k: v for k, v in d.items() if v})
            cols = {k for r in crow for k in r}
            order = {k: i for i, k in enumerate(sorted(cols, key=lambda k: ({'h': 0, 'c': 1, 'z': 2}[k[0]], k[1])))}
            return rref(crow, order), len(rows)
        pa, na = project(xa, exa_set, lambda w: pi[w], lam)
        pb, nb = project(xb, exb_set, lambda w: w, {})
        def split(piv, helpers_tag='h'):
            hp = {c: r for c, r in piv.items() if c[0] == 'h'}
            cp = {c: r for c, r in piv.items() if c[0] != 'h'}
            return hp, cp
        ha, ca = split(pa)
        hb, cb = split(pb)
        ok = True
        for nm, helpers, hp in (('file 1', exA, ha), ('file 2', exB, hb)):
            missing = [w for w in helpers if ('h', w) not in hp]
            mixed = [c for c, r in hp.items() if any(k[0] == 'h' and k != c for k in r)]
            if missing or mixed:
                say('FIRST DIFFERENCE: in %s, %d helper wire(s) are not determined by the common wires (%d without pivot, %d depend on another helper)' % (nm, len(missing) + len(mixed), len(missing), len(mixed)))
                ok = False
        if not ok:
            return 'different'
        say('helper wires: all %d of file 1 and all %d of file 2 are determined by the common wires through linear rows' % (len(exA), len(exB)))
        if ca != cb:
            only_a = [c for c in ca if c not in cb or ca[c] != cb[c]]
            only_b = [c for c in cb if c not in ca or ca.get(c) != cb[c]]
            say('FIRST DIFFERENCE: linear relations among the common wires differ: %d reduced row(s) of file 1 not in file 2, %d of file 2 not in file 1 (ranks %d vs %d)' % (len(only_a), len(only_b), len(ca), len(cb)))
            for c in only_a[:2]:
                say('  file 1 (common-wire numbering = file 2): ' + ' + '.join('%s*%s%d' % (v if v < P // 2 else v - P, k[0], k[1]) for k, v in sorted(ca[c].items()))[:240])
            for c in only_b[:2]:
                say('  file 2: ' + ' + '.join('%s*%s%d' % (v if v < P // 2 else v - P, k[0], k[1]) for k, v in sorted(cb[c].items()))[:240])
            return 'different'
        if ctx is not None:
            ctx.update(xa=xa, xb=xb, pi=pi, hb=hb, exB=exB, lam=lam)
        say('linear relations among the common wires: rank %d in both, reduced row echelon forms equal (file 1 had %d linear rows, file 2 had %d)' % (len(ca), na, nb))
        # 3b. quadratic rows, with each C side reduced modulo the (now verified equal) linear space over the common wires,
        # so that the representation chosen by the elimination does not matter
        def reduce_C(C, mapw, piv, helpers, lamx):
            d = {}
            for w, c in C:
                if w == 0:
                    k = ('z', 0)
                elif w < nfix:
                    k = ('c', w)
                elif w in helpers:
                    k = ('h', w)
                else:
                    k = ('c', mapw(w))
                    c = c * lamx.get(w, 1) % P
                d[k] = (d.get(k, 0) + c) % P
            for k in [k for k in d if k in piv]:
                f = d.get(k, 0)
                if not f:
                    continue
                for k2, v in piv[k].items():
                    nv = (d.get(k2, 0) - f * v) % P
                    if nv:
                        d[k2] = nv
                    else:
                        d.pop(k2, None)
            if any(k[0] == 'h' for k in d):
                return None
            return [(0 if k[0] == 'z' else k[1], v) for k, v in d.items() if v]
        qa2 = [tuple(reduce_C(lc, lambda w: pi[w], pa, exa_set, lam) for lc in c) for c in qa]
        qb2 = [tuple(reduce_C(lc, lambda w: w, pb, exb_set, {}) for lc in c) for c in qb]
        left = [c for c in qa2 + qb2 if any(lc is None for lc in c)]
        if left:
            say('FIRST DIFFERENCE: %d quadratic row(s) mention a helper wire that the linear rows do not determine' % len(left))
            return 'different'
        qa, qb = qa2, qb2
        cx = Counter(cmp.cons_key(c) for c in qa)
        cy = Counter(cmp.cons_key(c) for c in qb)
        if cx != cy:
            dx, dy = cx - cy, cy - cx
            say('FIRST DIFFERENCE: quadratic rows differ under the matching: %d only in file 1, %d only in file 2 (of %d / %d)' % (sum(dx.values()), sum(dy.values()), len(qa), len(qb)))
            for k in list(dx)[:2]:
                c = next(c for c in qa if cmp.cons_key(c) == k)
                say('  file 1: ' + ' * '.join('(%s)' % show(dict(lc)) for lc in c[:2]) + ' = (%s)' % show(dict(c[2])))
            for k in list(dy)[:2]:
                c = next(c for c in qb if cmp.cons_key(c) == k)
                say('  file 2: ' + ' * '.join('(%s)' % show(dict(lc)) for lc in c[:2]) + ' = (%s)' % show(dict(c[2])))
            return 'different'
        say('quadratic rows: %d in each file, equal under the matching (exact check)' % len(qa))
        return 'equivalent'


    verdict = finish(dict(pi), say)
    if verdict == 'different' and amb:
        import itertools
        quiet = lambda *a, **k: None
        import math
        total = 1
        for a_, b_, v in amb:
            total *= math.factorial(len(b_))
            if total > 4096:
                break
        if total <= 4096:
            options = [list(itertools.permutations(b_)) for a_, b_, v in amb]
            tried = 0
            say('searching pairings of the tied wires; the reason the first one fails is shown:')
            for combo in itertools.product(*options):
                tried += 1
                p2 = dict(pi)
                for (a_, b_, v), perm in zip(amb, combo):
                    for x, y in zip(a_, perm):
                        p2[x] = y
                if finish(p2, say if tried == 1 else quiet) == 'equivalent':
                    say('wires tied by value (%d in %d classes) paired by search: pairing %d of %d passed all the exact checks below' % (n_amb, len(amb), tried, total))
                    return finish(p2, say)
            say('no pairing of the %d tied wire classes (%d combinations) passed the exact checks' % (len(amb), total))
        else:
            say('too many pairings to search (%d)' % total)
    return verdict


def main(argv):
    a = argv[1:]
    pos = []
    wa, wb = [], []
    cur = pos
    for x in a:
        if x == '--wit-a':
            cur = wa
        elif x == '--wit-b':
            cur = wb
        else:
            cur.append(x)
    if len(pos) != 2 or not wa or len(wa) != len(wb):
        print(__doc__)
        return 2
    ra, rb = cmp.read_r1cs(pos[0]), cmp.read_r1cs(pos[1])
    res = analyse(ra, rb, [read_wtns(x) for x in wa], [read_wtns(x) for x in wb])
    print('RESULT: ' + ('EQUIVALENT UP TO HELPER WIRES' if res == 'equivalent' else res.upper()))
    return {'equivalent': 0, 'different': 1}.get(res, 2)


if __name__ == '__main__':
    sys.exit(main(sys.argv))
