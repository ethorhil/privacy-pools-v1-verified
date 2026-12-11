#!/usr/bin/env python3
"""Writes the inputs for the depth-check test: a base honest input (named JSON for the deployed generator) with stateTreeDepth and/or ASPTreeDepth replaced.
usage: match-depth-check.py base.json outdir  -> outdir/<case>.json (named) and outdir/<case>.in.json ({'in': [78 values]}) and outdir/cases.txt (one case name per line)
Cases: depth value d in D for the state tree only ('s'), the ASP tree only ('a'), and both ('b', for the p-1, p-31 values only)."""
import json, sys, os
P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
NAMES = "withdrawnValue stateRoot stateTreeDepth ASPRoot ASPTreeDepth context label existingValue existingNullifier existingSecret newNullifier newSecret".split()
base = json.load(open(sys.argv[1])); out = sys.argv[2]; os.makedirs(out, exist_ok=True)
D = [('0', 0), ('32', 32), ('33', 33), ('64', 64), ('p-1', P - 1), ('p-30', P - 30), ('p-31', P - 31), ('p-32', P - 32), ('p-33', P - 33), ('(p-1)/2', (P - 1) // 2)]
cases = []
def emit(name, st, asp):
    d = dict(base)
    if st is not None: d['stateTreeDepth'] = str(st)
    if asp is not None: d['ASPTreeDepth'] = str(asp)
    json.dump(d, open('%s/%s.json' % (out, name), 'w'))
    ins = [d[k] for k in NAMES] + list(d['stateSiblings']) + [d['stateIndex']] + list(d['ASPSiblings']) + [d['ASPIndex']]
    assert len(ins) == 78
    json.dump({'in': [str(x) for x in ins]}, open('%s/%s.in.json' % (out, name), 'w'))
    cases.append(name)
emit('base', None, None)
for tag, v in D:
    n = tag.replace('/', 'over').replace('(', '').replace(')', '')
    emit('state_' + n, v, None); emit('asp_' + n, None, v)
    if tag in ('p-1', 'p-31', '33'): emit('both_' + n, v, v)
open(out + '/cases.txt', 'w').write('\n'.join(cases) + '\n')
