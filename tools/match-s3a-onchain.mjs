// S3a on the deployed withdrawal verifier (statement/ASSUMPTIONS.md, S3a). Read-only: eth_getCode and eth_call (verifyProof is `view`); nothing is sent.
// (i) the verifying key in the deployed bytecode: each of the 9 IC points of final-keys/withdraw.vkey, as the (x, y) constants found in the deployed code,
//     is not the point at infinity (0,0) and lies on y^2 = x^3 + 3.
// (ii) a valid proof (made locally from the deployed circuit's generator and the final proving key) is given to the DEPLOYED verifier's verifyProof directly:
//     the honest signals are accepted (control); for each of the 8 public signals in turn, that signal changed (+1) with the proof unchanged is rejected.
// usage: DEPS_DIR=.../deps node match-s3a-onchain.mjs <proof.json> <public.json> <withdraw.vkey> [rpc-url]
import { createRequire } from "module";
import fs from "fs";
const { createPublicClient, http } = createRequire(process.env.DEPS_DIR + "/")("viem");
const [proofF, pubF, vkF] = process.argv.slice(2, 5), rpc = process.argv[5] || "https://rpc.mevblocker.io";
const client = createPublicClient({ transport: http(rpc) });
const VERIFIER = "0x022891f938ae7fdc8ab9ead0fbf50aba8c897d6d", POOL = "0xf241d57c6debae225c0f2e6ea1529373c9a9c9fb";
const Q = 21888242871839275222246405745257275088548364400416034343698204186575808495617n, FQ = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const BASE = 21888242871839275222246405745257275088696311157297823662689037894645226208583n; // base field of BN254
console.log("rpc", rpc, "block", String(await client.getBlockNumber()), "verifier", VERIFIER);
const got = await client.call({ to: POOL, data: "0x8735eb2b" });
console.log("pool.WITHDRAWAL_VERIFIER() =", "0x" + got.data.slice(-40), "(equal to the address used:", ("0x" + got.data.slice(-40)).toLowerCase() === VERIFIER, ")");
const code = (await client.getCode({ address: VERIFIER })).slice(2), b = Buffer.from(code, "hex"), imm = new Set();
for (let i = 0; i < b.length;) { const op = b[i]; if (op >= 0x60 && op <= 0x7f) { const n = op - 0x5f; imm.add(BigInt("0x" + b.subarray(i + 1, i + 1 + n).toString("hex"))); i += 1 + n; } else i++; }
const vk = JSON.parse(fs.readFileSync(vkF));
console.log("\n(i) IC points of the key in the deployed code (", vk.IC.length, "points; nPublic", vk.nPublic, ")");
let ok1 = true;
vk.IC.forEach((p, i) => {
  const x = BigInt(p[0]), y = BigInt(p[1]);
  const inCode = imm.has(x) && imm.has(y), inf = x === 0n && y === 0n, onCurve = (y * y - x * x * x - 3n) % BASE === 0n;
  console.log(`  IC${i}${i ? " (public signal #" + (i - 1) + ")" : " (constant)"}: x,y found in the deployed code: ${inCode}; point at infinity: ${inf}; on curve: ${onCurve}`);
  if (!inCode || inf || !onCurve) ok1 = false;
});
console.log("(i) RESULT:", ok1 ? "PASS" : "FAIL");
const proof = JSON.parse(fs.readFileSync(proofF)), pub = JSON.parse(fs.readFileSync(pubF)).map(BigInt);
const pA = [BigInt(proof.pi_a[0]), BigInt(proof.pi_a[1])];
const pB = [[BigInt(proof.pi_b[0][1]), BigInt(proof.pi_b[0][0])], [BigInt(proof.pi_b[1][1]), BigInt(proof.pi_b[1][0])]];
const pC = [BigInt(proof.pi_c[0]), BigInt(proof.pi_c[1])];
const abi = [{ type: "function", name: "verifyProof", stateMutability: "view", inputs: [{ name: "_pA", type: "uint256[2]" }, { name: "_pB", type: "uint256[2][2]" }, { name: "_pC", type: "uint256[2]" }, { name: "_pubSignals", type: "uint256[8]" }], outputs: [{ type: "bool" }] }];
const call = s => client.readContract({ address: VERIFIER, abi, functionName: "verifyProof", args: [pA, pB, pC, s] });
const names = ["newCommitmentHash", "existingNullifierHash", "withdrawnValue", "stateRoot", "stateTreeDepth", "ASPRoot", "ASPTreeDepth", "context"];
console.log("\n(ii) verifyProof on the deployed verifier");
const honest = await call(pub); console.log("  honest signals:", honest);
let ok2 = honest === true;
for (let i = 0; i < 8; i++) {
  const s = [...pub]; s[i] = (s[i] + 1n) % Q; const r = await call(s);
  console.log(`  pubSignals[${i}] (${names[i]}) + 1, proof unchanged: ${r}`); if (r !== false) ok2 = false;
}
console.log("(ii) RESULT:", ok2 ? "PASS" : "FAIL");
