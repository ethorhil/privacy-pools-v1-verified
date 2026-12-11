// What the statement requires for the commitment circuit (statement/PPStatement/Basic.lean and
// Commitment.lean), computed with the project's own Poseidon (maci-crypto), independently of any circuit:
//   C1: commitmentHash = h3(value, label, h2(nullifier, secret));   C2: nullifierHash = h1(nullifier).
// usage: PPCORE=.../pp-core node match-statement-oracle.mjs in.json   -> prints JSON {commitmentHash, nullifierHash}
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.PPCORE + "/package.json");
const { poseidon } = require("maci-crypto/build/ts/hashing.js");
const i = JSON.parse(fs.readFileSync(process.argv[2]));
const [v, l, n, s] = [i.value, i.label, i.nullifier, i.secret].map(BigInt);
console.log(JSON.stringify({
  commitmentHash: poseidon([v, l, poseidon([n, s])]).toString(),
  nullifierHash: poseidon([n]).toString(),
}));
