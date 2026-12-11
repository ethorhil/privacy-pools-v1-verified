// Statement assumption S7: the three numbers of the pool's first deposit, read-only from Ethereum (eth_getLogs, eth_call, eth_getTransactionReceipt only).
// Finds the Deposited event of PrivacyPool ETH whose _commitment is the CSV's first leaf (PPStatement/Vectors.lean `firstLeaf`), prints the transaction,
// checks Poseidon([_value,_label,_precommitmentHash]) = _commitment with the project's Poseidon (maci-crypto) and _label = keccak256(abi.encodePacked(SCOPE, 1)) % r.
// usage: DEPS_DIR=.../deps PPCORE=.../pp-core node match-deposit-vector.mjs [rpc-url] [fromBlock] [toBlock]
import { createRequire } from "module";
const requireD = createRequire(process.env.DEPS_DIR + "/");
const { createPublicClient, http, keccak256, encodePacked, toEventSelector } = requireD("viem");
const requireP = createRequire(process.env.PPCORE + "/package.json");
const { poseidon } = requireP("maci-crypto/build/ts/hashing.js");
const rpc = process.argv[2] || "https://rpc.mevblocker.io";   // publicnode refuses archive requests; mevblocker allows 10000 blocks per eth_getLogs
let from = BigInt(process.argv[3] || 0); const to = BigInt(process.argv[4] || 0);
const client = createPublicClient({ transport: http(rpc) });
const POOL = "0xf241d57c6debae225c0f2e6ea1529373c9a9c9fb";
const FIRST_LEAF = 3614506223834404582640014491139761496223656995176678669594431606502209524866n;
const R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const topic0 = toEventSelector("Deposited(address,uint256,uint256,uint256,uint256)");
const head = await client.getBlockNumber();
console.log("rpc", rpc, "head block", String(head), "pool", POOL, "topic0", topic0);
const end = to || head, STEP = 9999n;
if (!from) {  // first block with code at the pool address, by bisection on eth_getCode (read-only)
  let lo = 20000000n, hi = end; const has = async n => (await client.getCode({ address: POOL, blockNumber: n })) !== undefined;
  if (await has(lo)) { console.log("code already at", lo); process.exit(1); }
  while (hi - lo > 1n) { const mid = (lo + hi) / 2n; if (await has(mid)) hi = mid; else lo = mid; }
  from = hi; console.log("first block with code at the pool address:", String(from));
}
let found = null;
for (let a = from; a <= end && !found; a += STEP) {
  const b = a + STEP - 1n < end ? a + STEP - 1n : end;
  const logs = await client.request({ method: "eth_getLogs", params: [{ address: POOL, topics: [topic0], fromBlock: "0x" + a.toString(16), toBlock: "0x" + b.toString(16) }] });
  console.log(`blocks ${a}..${b}: ${logs.length} Deposited events`);
  if (logs.length === 0 && a > from + 2000000n) break;
  for (const l of logs) {
    const d = l.data.slice(2), w = i => BigInt("0x" + d.slice(64 * i, 64 * i + 64));
    const ev = { commitment: w(0), label: w(1), value: w(2), pre: w(3) };
    if (ev.commitment === FIRST_LEAF) { found = { l, ev }; break; }
  }
}
if (!found) { console.log("first-leaf event NOT found in range"); process.exit(1); }
const { l, ev } = found;
console.log("\ntransaction", l.transactionHash, "block", BigInt(l.blockNumber).toString(), "logIndex", BigInt(l.logIndex).toString(), "depositor", "0x" + l.topics[1].slice(-40));
console.log("_commitment          ", ev.commitment.toString());
console.log("_label               ", ev.label.toString());
console.log("_value               ", ev.value.toString());
console.log("_precommitmentHash   ", ev.pre.toString());
const h3 = poseidon([ev.value, ev.label, ev.pre]);
console.log("\nPoseidon3([_value,_label,_precommitmentHash]) = _commitment:", h3 === ev.commitment, "; equals firstLeaf:", h3 === FIRST_LEAF);
console.log("(wrong order check) Poseidon3([_label,_value,_pre]) = _commitment:", poseidon([ev.label, ev.value, ev.pre]) === ev.commitment);
const scope = await client.readContract({ address: POOL, abi: [{ type: "function", name: "SCOPE", inputs: [], outputs: [{ type: "uint256" }], stateMutability: "view" }], functionName: "SCOPE" });
const lab = BigInt(keccak256(encodePacked(["uint256", "uint256"], [scope, 1n]))) % R;
console.log("SCOPE", scope.toString(), "; keccak256(abi.encodePacked(SCOPE, 1)) % r = _label:", lab === ev.label);
const rc = await client.getTransactionReceipt({ hash: l.transactionHash });
console.log("receipt status", rc.status, "to", rc.to, "events in tx", rc.logs.length);
