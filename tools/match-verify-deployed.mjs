// Read-only: `verifyProof` of the deployed withdrawal verifier (eth_call) on one proof. usage: DEPS_DIR=... node match-verify-deployed.mjs proof.json public.json [rpc]
import { createRequire } from "module"; import fs from "fs";
const { createPublicClient, http } = createRequire(process.env.DEPS_DIR + "/")("viem");
const client = createPublicClient({ transport: http(process.argv[4] || "https://rpc.mevblocker.io") });
const proof = JSON.parse(fs.readFileSync(process.argv[2])), pub = JSON.parse(fs.readFileSync(process.argv[3])).map(BigInt);
const abi = [{ type: "function", name: "verifyProof", stateMutability: "view", inputs: [{ name: "_pA", type: "uint256[2]" }, { name: "_pB", type: "uint256[2][2]" }, { name: "_pC", type: "uint256[2]" }, { name: "_pubSignals", type: "uint256[8]" }], outputs: [{ type: "bool" }] }];
const B = x => BigInt(x);
const r = await client.readContract({ address: "0x022891f938ae7fdc8ab9ead0fbf50aba8c897d6d", abi, functionName: "verifyProof",
  args: [[B(proof.pi_a[0]), B(proof.pi_a[1])], [[B(proof.pi_b[0][1]), B(proof.pi_b[0][0])], [B(proof.pi_b[1][1]), B(proof.pi_b[1][0])]], [B(proof.pi_c[0]), B(proof.pi_c[1])], pub] });
console.log(r);
