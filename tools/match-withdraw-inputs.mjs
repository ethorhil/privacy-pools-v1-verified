// Valid Withdraw(32) inputs for the deployed circuit, varied (tree depths, leaf positions, values), seeded.
// Built as packages/circuits/tests/withdrawal.test.ts builds them (maci-crypto Poseidon, @zk-kit/lean-imt).
// usage: DEPS_DIR=.../deps PPCORE=.../pp-core node match-withdraw-inputs.mjs <outdir> <count> [seed] [mode]
// mode 'tree' (default): real LeanIMT trees of small depth, as the project's tests. mode 'path': a full-depth path
// with random siblings (some zero) and random index bits, root computed by the circuit's rule, depths random <= 32;
// exercises every level, as the deployed trees (2^31 leaves) cannot be built.
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.PPCORE + "/package.json");
const { poseidon } = require("maci-crypto/build/ts/hashing.js");
const { LeanIMT } = createRequire(process.env.DEPS_DIR + "/package.json")("@zk-kit/lean-imt");
const [outdir, count, seedArg, mode] = [process.argv[2], Number(process.argv[3]), Number(process.argv[4] || 1), process.argv[5] || 'tree'];
let s = BigInt(seedArg) * 0x9E3779B97F4A7C15n + 12345n;
const next = () => { s ^= s << 13n; s &= (1n << 64n) - 1n; s ^= s >> 7n; s ^= s << 17n; s &= (1n << 64n) - 1n; return s; };
const rnd = bits => { let x = 0n; for (let i = 0; i < Math.ceil(bits / 64); i++) x = (x << 64n) | next(); return x & ((1n << BigInt(bits)) - 1n); };
const hash = (a, b) => poseidon([a, b]);
const pad = (a, n) => { const r = [...a]; while (r.length < n) r.push(0n); return r; };
fs.mkdirSync(outdir, { recursive: true });
for (let k = 0; k < count; k++) {
  const label = rnd(120) + 1n, nullifier = rnd(200) + 1n, secret = rnd(200) + 1n;
  const existingValue = mode === 'path' ? rnd(128) | (1n << 127n) : rnd(100) + 1000n, withdrawn = mode === 'path' ? rnd(127) : rnd(90) % existingValue;
  const pre = poseidon([nullifier, secret]);
  const depositHash = poseidon([existingValue, label, pre]);
  let sproof, aproof, sd, ad;
  if (mode === 'path') {
    const walk = leaf => {
      const siblings = [], index = rnd(32); let node = leaf;
      for (let i = 0; i < 32; i++) {
        const sib = rnd(3) === 0n ? 0n : rnd(250) + 1n; siblings.push(sib);
        if (sib !== 0n) node = ((index >> BigInt(i)) & 1n) ? hash(sib, node) : hash(node, sib);
      }
      return { root: node, siblings, index };
    };
    sproof = walk(depositHash); aproof = walk(label); sd = Number(rnd(8)) % 33; ad = Number(rnd(8)) % 33;
  } else {
    const mk = (leaf, n) => { const t = new LeanIMT(hash); const pos = Number(rnd(8)) % (n + 1); for (let i = 0; i < n + 1; i++) t.insert(i === pos ? leaf : rnd(100) + 5n); return [t, pos]; };
    const [st, sp] = mk(depositHash, 1 + (k % 5)), [at, ap] = mk(label, 1 + ((k * 3) % 6));
    sproof = st.generateProof(sp); aproof = at.generateProof(ap); sd = st.depth; ad = at.depth;
  }
  const input = {
    withdrawnValue: withdrawn, stateRoot: sproof.root, stateTreeDepth: sd, ASPRoot: aproof.root, ASPTreeDepth: ad,
    context: rnd(250), label, existingValue, existingNullifier: nullifier, existingSecret: secret,
    newNullifier: rnd(200) + 1n, newSecret: rnd(200) + 1n,
    stateSiblings: pad(sproof.siblings, 32), stateIndex: sproof.index, ASPSiblings: pad(aproof.siblings, 32), ASPIndex: aproof.index,
  };
  fs.writeFileSync(`${outdir}/in${k}.json`, JSON.stringify(input, (_, v) => typeof v === "bigint" ? v.toString() : v, 1));
}
console.log(`wrote ${count} inputs to ${outdir}`);
