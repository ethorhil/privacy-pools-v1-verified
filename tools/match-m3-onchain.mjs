// M3 (read-only): compare the verifier contracts deployed on Ethereum with final-keys/*.vkey.
// Only eth_call and eth_getCode are sent. usage: node match-m3-onchain.mjs <pp-core packages dir> [rpc-url]
// run with NODE_PATH or from a dir where `viem` resolves; here: match/work/deps/node_modules.
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const { createPublicClient, http, keccak256 } = require("viem");
const pk = process.argv[2];
const rpc = process.argv[3] || "https://ethereum-rpc.publicnode.com";
const client = createPublicClient({ transport: http(rpc) });
const POOL = "0xf241d57c6debae225c0f2e6ea1529373c9a9c9fb";
const docs = { withdraw: "0x022891f938ae7fdc8ab9ead0fbf50aba8c897d6d", commitment: "0xa45aca8604a73d80c551faad6355a5c3a5565ec6" };
const sel = { withdraw: "0x8735eb2b", commitment: "0xda662925" }; // WITHDRAWAL_VERIFIER(), RAGEQUIT_VERIFIER()
console.log("rpc", rpc, "block", String(await client.getBlockNumber()));
const poolCode = await client.getCode({ address: POOL });
console.log("pool", POOL, "code bytes", (poolCode.length - 2) / 2);
for (const c of ["withdraw", "commitment"]) {
  const r = await client.call({ to: POOL, data: sel[c] });
  const fromPool = "0x" + r.data.slice(-40);
  console.log(`\n== ${c}: verifier address from pool getter ${sel[c]}: ${fromPool}; deployments.md says ${docs[c]}; equal: ${fromPool.toLowerCase() === docs[c]}`);
  const code = (await client.getCode({ address: fromPool })).slice(2);
  console.log("deployed code bytes", code.length / 2, "keccak256", keccak256("0x" + code));
  // collect PUSH1..PUSH32 immediates by walking opcodes (solc drops leading zero bytes: PUSH31 etc.)
  const b = Buffer.from(code, "hex"); const imm = new Set();
  for (let i = 0; i < b.length;) { const op = b[i]; if (op >= 0x60 && op <= 0x7f) { const n = op - 0x5f; imm.add(BigInt("0x" + b.subarray(i + 1, i + 1 + n).toString("hex")).toString()); i += 1 + n; } else i++; }
  const vk = JSON.parse(fs.readFileSync(`${pk}/circuits/trusted-setup/final-keys/${c}.vkey`));
  const want = []; const add = (n, v) => want.push([n, String(v)]);
  add("alpha.x", vk.vk_alpha_1[0]); add("alpha.y", vk.vk_alpha_1[1]);
  for (const [n, k] of [["beta", "vk_beta_2"], ["gamma", "vk_gamma_2"], ["delta", "vk_delta_2"]]) for (const i of [0, 1]) for (const j of [0, 1]) add(`${n}[${i}][${j}]`, vk[k][i][j]);
  vk.IC.forEach((p, i) => { add(`IC${i}.x`, p[0]); add(`IC${i}.y`, p[1]); });
  const miss = want.filter(([, v]) => !imm.has(v));
  console.log(`vkey constants (${want.length}: alpha, beta, gamma, delta, ${vk.IC.length} IC points) found as PUSHn immediates in deployed code: ${want.length - miss.length}/${want.length}`, miss.length ? "MISSING " + miss.map(m => m[0]).join(",") : "");
  fs.writeFileSync(`${process.env.OUT_DIR}/${c}-deployed.hex`, code);
}
