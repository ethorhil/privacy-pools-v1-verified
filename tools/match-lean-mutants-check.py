# One assignment of the commitment circuit against the statement: prints "inputs-as-given|C1|C2|commitment|nullifierHash".
# usage: match-lean-mutants-check.py witness.wtns requirements.json inputs.json
# '-' means the statement clause holds, 'C1'/'C2' that the assignment violates it (outputs differ from the requirement).
import importlib.util, json, os, sys
here = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('sem', here + '/match-r1cs-semantic.py')
sem = importlib.util.module_from_spec(sp); sp.loader.exec_module(sem)
w = sem.read_wtns(sys.argv[1]); req = json.load(open(sys.argv[2])); inp = json.load(open(sys.argv[3]))
c, nh = str(w[1]), str(w[2])
ok_in = [str(w[k]) for k in (3, 4, 5, 6)] == [inp['value'], inp['label'], inp['nullifier'], inp['secret']]
print('%d|%s|%s|%s|%s' % (1 if ok_in else 0, 'C1' if c != req['commitmentHash'] else '-', 'C2' if nh != req['nullifierHash'] else '-', c[:12], nh[:12]))
