// Withdraw: attack inputs for the Lean-copy mutants, and the statement check of an accepted assignment.
// Statement: statement/, PPStatement/Withdraw.lean (W1..W5).
// W1 climb(spent commitment, statePath) = stateRoot; W2 climb(label, aspPath) = ASPRoot; W3 existingNullifierHash = h1(existingNullifier);
// W4 withdrawnValue.val <= existingValue.val and newCommitmentHash = commitment(existingValue - withdrawnValue, label, newNullifier, newSecret);
// W5 newNullifier <> existingNullifier.  h1,h2,h3 = Poseidon on 1,2,3 inputs (maci-crypto); commitment v l n s = h3 v l (h2 n s).
// The path of a tree is read off its inputs as PP/Main.lean's `pathOf` does: one step per non-zero sibling, bottom up, the node on the left
// when index bit i is 0. Computed here independently of any circuit.
// usage: PPCORE=.../pp-core node match-withdraw-attacks.mjs gen <mutant> <seed> <out.json>   -> writes {in: [78 values], named: {...}}
//        PPCORE=.../pp-core node match-withdraw-attacks.mjs check <assignment.json>         -> assignment {in:[78], out:[newCommitmentHash, existingNullifierHash]};
//                                                                                              prints e.g. "W1 W4" (violated clauses) or "-"
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.PPCORE + "/package.json");
const { poseidon } = require("maci-crypto/build/ts/hashing.js");
const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const h1 = a => poseidon([a]), h2 = (a, b) => poseidon([a, b]), h3 = (a, b, c) => poseidon([a, b, c]);
const commitment = (v, l, n, s) => h3(v, l, h2(n, s));
const NAMES = ["withdrawnValue", "stateRoot", "stateTreeDepth", "ASPRoot", "ASPTreeDepth", "context", "label", "existingValue", "existingNullifier",
  "existingSecret", "newNullifier", "newSecret"];
const flat = d => [...NAMES.map(k => d[k]), ...d.stateSiblings, d.stateIndex, ...d.ASPSiblings, d.ASPIndex].map(BigInt);
const named = a => { const d = {}; NAMES.forEach((k, i) => d[k] = a[i]); d.stateSiblings = a.slice(12, 44); d.stateIndex = a[44]; d.ASPSiblings = a.slice(45, 77); d.ASPIndex = a[77]; return d; };
const steps = (sibs, index) => sibs.map((s, i) => [s, ((index >> BigInt(i)) & 1n) === 0n]).filter(([s]) => s !== 0n);
const climb = (x, st) => st.reduce((n, [s, left]) => left ? h2(n, s) : h2(s, n), x);
const walk = (leaf, sibs, index) => { let n = leaf; sibs.forEach((s, i) => { if (s !== 0n) n = ((index >> BigInt(i)) & 1n) ? h2(s, n) : h2(n, s); }); return n; };
const mode = process.argv[2];
if (mode === "check") {
  const j = JSON.parse(fs.readFileSync(process.argv[3])); const a = j.in.map(BigInt), [nc, nh] = j.out.map(BigInt); const d = named(a);
  const spent = commitment(d.existingValue, d.label, d.existingNullifier, d.existingSecret), bad = [];
  if (climb(spent, steps(d.stateSiblings, d.stateIndex)) !== d.stateRoot) bad.push("W1");
  if (climb(d.label, steps(d.ASPSiblings, d.ASPIndex)) !== d.ASPRoot) bad.push("W2");
  if (nh !== h1(d.existingNullifier)) bad.push("W3");
  if (!(d.withdrawnValue <= d.existingValue && nc === commitment(((d.existingValue - d.withdrawnValue) % P + P) % P, d.label, d.newNullifier, d.newSecret))) bad.push("W4");
  if (d.newNullifier === d.existingNullifier) bad.push("W5");
  console.log(bad.length ? bad.join(" ") : "-");
} else {
  const [m, seed, out] = [process.argv[3], BigInt(process.argv[4]), process.argv[5]];
  let s = seed * 0x9E3779B97F4A7C15n + 12345n;
  const next = () => { s ^= s << 13n; s &= (1n << 64n) - 1n; s ^= s >> 7n; s ^= s << 17n; s &= (1n << 64n) - 1n; return s; };
  const rnd = bits => { let x = 0n; for (let i = 0; i < Math.ceil(bits / 64); i++) x = (x << 64n) | next(); return x & ((1n << BigInt(bits)) - 1n); };
  const sib = () => Array.from({ length: 32 }, () => rnd(3) === 0n ? 0n : rnd(250) + 1n);
  const d = { label: rnd(120) + 1n, existingNullifier: rnd(200) + 1n, existingSecret: rnd(200) + 1n, newNullifier: rnd(200) + 1n, newSecret: rnd(200) + 1n,
    existingValue: 1000000n + rnd(10), withdrawnValue: 1000n + rnd(10), context: rnd(250), stateTreeDepth: 20n, ASPTreeDepth: 20n,
    stateSiblings: sib(), stateIndex: rnd(32), ASPSiblings: sib(), ASPIndex: rnd(32) };
  const E = () => commitment(d.existingValue, d.label, d.existingNullifier, d.existingSecret);
  d.stateRoot = walk(E(), d.stateSiblings, d.stateIndex); d.ASPRoot = walk(d.label, d.ASPSiblings, d.ASPIndex);
  switch (m) {
    case "w1": d.newNullifier = d.existingNullifier; break;
    case "w2": d.withdrawnValue = d.existingValue + 1n; break;
    case "w3": d.withdrawnValue = P - 1n; break;
    case "w4": d.stateTreeDepth = 1000n; d.ASPTreeDepth = 1000n; break;
    case "w5": d.stateRoot += 1n; break;
    case "w6": d.ASPRoot += 1n; break;
    case "w7": d.ASPRoot = walk(E(), d.ASPSiblings, d.ASPIndex); break;
    case "w12": d.stateRoot = walk(0n, d.stateSiblings, d.stateIndex); d.ASPRoot = walk(0n, d.ASPSiblings, d.ASPIndex); break;
    case "w8": case "w9": case "w10": case "w11": case "honest": break;
    default: throw new Error("unknown mutant " + m);
  }
  fs.writeFileSync(out, JSON.stringify({ in: flat(d).map(String) }));
}
