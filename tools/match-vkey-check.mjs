// Statement assumption S3: structure of the IC points of a final vkey. A public signal i is bound to the proof
// only if IC[i+1] is a non-zero point that is not a small combination of the other IC points.
// usage: DEPS_DIR=.../deps node match-vkey-check.mjs <vkey.json> <name> [<name> ...]
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const { buildBn128 } = require("ffjavascript");
const curve = await buildBn128(true);
const G1 = curve.G1;
const vk = JSON.parse(fs.readFileSync(process.argv[2]));
const names = process.argv.slice(3);
const IC = vk.IC.map(p => G1.fromObject(p.map(BigInt)));
console.log(`vkey ${process.argv[2]}: nPublic ${vk.nPublic}, IC points ${IC.length} (= nPublic + 1: ${IC.length === vk.nPublic + 1})`);
const label = i => i === 0 ? "IC0 (constant)" : `IC${i} (public signal #${i - 1} ${names[i - 1] || ""})`;
let bad = 0;
for (let i = 0; i < IC.length; i++) {
  const zero = G1.isZero(IC[i]);
  const onCurve = G1.isValid ? G1.isValid(IC[i]) : true;
  if (zero) bad++;
  console.log(`  ${label(i)}: ${zero ? "ZERO POINT" : "non-zero"}${onCurve ? "" : ", NOT ON CURVE"}`);
}
// small relations a*IC_i +/- b*IC_j = 0 (1 <= i < j; a,b in [1,12]), and IC_i = k*IC_0 (k in [1,12], +/-)
let rel = 0, tested = 0;
for (let i = 1; i < IC.length; i++) for (let j = i + 1; j < IC.length; j++)
  for (let a = 1; a <= 12; a++) for (let b = 1; b <= 12; b++) {
    const x = G1.timesScalar(IC[i], BigInt(a)), y = G1.timesScalar(IC[j], BigInt(b));
    tested += 2;
    if (G1.eq(x, y)) { rel++; console.log(`  RELATION: ${a}*IC${i} = ${b}*IC${j}`); }
    if (G1.isZero(G1.add(x, y))) { rel++; console.log(`  RELATION: ${a}*IC${i} = -${b}*IC${j}`); }
  }
for (let i = 1; i < IC.length; i++) for (let k = 1; k <= 12; k++) {
  const y = G1.timesScalar(IC[0], BigInt(k)); tested += 2;
  if (G1.eq(IC[i], y)) { rel++; console.log(`  RELATION: IC${i} = ${k}*IC0`); }
  if (G1.isZero(G1.add(IC[i], y))) { rel++; console.log(`  RELATION: IC${i} = -${k}*IC0`); }
}
// sanity: the scan can find a relation (control): 3*IC1 vs a point built as 3*IC1
const ctl = G1.eq(G1.timesScalar(IC[1], 3n), G1.add(G1.add(IC[1], IC[1]), IC[1]));
console.log(`control: 3*IC1 equals IC1+IC1+IC1 under this arithmetic: ${ctl}`);
console.log(`small relations tested: ${tested}, found: ${rel}; zero points: ${bad}`);
process.exit(bad || rel ? 1 : 0);
