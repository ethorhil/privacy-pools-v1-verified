// M3: compile the release's verifier contracts with the project's solc settings and compare the
// runtime bytecode with the code deployed on Ethereum (saved by match-m3-onchain.mjs).
// usage: DEPS_DIR=.../deps OUT_DIR=.../m3 node match-m3-compile.mjs <pp-core packages dir>
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const solc = require("solc");
console.log("solc", solc.version());
const pk = process.argv[2];
const files = { withdraw: ["WithdrawalVerifier", "contracts/verifiers/WithdrawalVerifier.sol"], commitment: ["CommitmentVerifier", "contracts/verifiers/CommitmentVerifier.sol"] };
for (const [c, [name, path]] of Object.entries(files)) {
  const src = fs.readFileSync(`${pk}/contracts/src/${path}`, "utf8");
  const deployed = fs.readFileSync(`${process.env.OUT_DIR}/${c}-deployed.hex`, "utf8").trim();
  for (const viaIR of [false, true]) for (const evmVersion of ["paris", "shanghai", "cancun"]) {
    const input = { language: "Solidity", sources: { "V.sol": { content: src } },
      settings: { viaIR, optimizer: { enabled: true, runs: 10000 }, evmVersion, metadata: { bytecodeHash: "none", appendCBOR: false },
        outputSelection: { "*": { "*": ["evm.deployedBytecode.object"] } } } };
    const out = JSON.parse(solc.compile(JSON.stringify(input)));
    const err = (out.errors || []).filter(e => e.severity === "error");
    if (err.length) { console.log(c, viaIR, evmVersion, "ERROR", err[0].message); continue; }
    const code = out.contracts["V.sol"][name].evm.deployedBytecode.object;
    console.log(`${c} ${name} viaIR=${viaIR} evm=${evmVersion}: ${code.length / 2} bytes vs deployed ${deployed.length / 2}; ${code === deployed ? "IDENTICAL" : "differs"}`);
  }
}
