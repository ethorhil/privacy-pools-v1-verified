// helper of match-poseidon-one.sh. `inputs <dir>`: writes xs.txt (test inputs, space separated) and sdk.txt ("x poseidon([x])" per line) with the SDK's library
// (maci-crypto 2.5.0, `poseidon`, as sdk/src/crypto.ts:2). PPCORE = match/work/pp-core.
import { createRequire } from "module";
import fs from "fs";
const { poseidon } = createRequire(process.env.PPCORE + "/package.json")("maci-crypto/build/ts/hashing.js");
const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
let s = 88172645463325252n; const M = (1n << 64n) - 1n;
const next = () => { s ^= s << 13n; s &= M; s ^= s >> 7n; s ^= s << 17n; s &= M; return s; };
const xs = [0n, 1n, 2n, 3n, 12345n, 1n << 64n, 1n << 128n, 1n << 253n, P - 1n, P - 2n, (P - 1n) / 2n];
while (xs.length < 60) { let x = 0n; for (let i = 0; i < 4; i++) x = (x << 64n) | next(); xs.push(x % P); }
const dir = process.argv[3];
fs.writeFileSync(dir + "/xs.txt", xs.map(String).join(" "));
fs.writeFileSync(dir + "/sdk.txt", xs.map(x => x + " " + poseidon([x])).join("\n") + "\n");
console.log("wrote", xs.length, "inputs and the SDK's poseidon([x]) to", dir);
