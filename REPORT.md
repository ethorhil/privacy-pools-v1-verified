# Report: Privacy Pools v1 circuits

Scope: Privacy Pools `v1.3.0` (`c312dcd5`), circuits `withdraw` (depth 32) and `commitment`, as
deployed for the ETH pool on Ethereum mainnet. Statement: `statement/`. Proof: `PP/`. Comparison
evidence: `match/REPORT.md`.

All of it, this report included, was produced by AI agents (Anthropic's Claude models) run and
directed by the repository owner. The Lean kernel checks the proofs; the statement, the comparison
and this report have had no independent human audit.

## 1. Result

- **Proved.** The Lean copy of both circuits satisfies the whole statement: the nine guarantees of
  [`statement/STATEMENT.md`](statement/STATEMENT.md), with no extra assumption and no cap on the
  tree depths. Theorem `PP.Top.top`; the listed theorems use only the axioms `propext`,
  `Classical.choice` and `Quot.sound`, and no `sorry` (`tools/check-proof.py`).
- **Tested.** The Lean copy and the deployed constraint files accept the same assignments of their
  common wires ("exact after adjustment", not an identical file). The deployed verifier contracts
  on Ethereum carry the keys made from those files.
- **Trusted.** Groth16 and its setup, Poseidon's collision resistance at the named places, CLean's
  exporter, the comparison tool, the Solidity contracts.
- **No bug found** in the circuits. The circuit's depth check is weaker than its comment says,
  with no effect (section 5).
- **Proved, on a model of the contract.** No sequence of deposits, withdrawals and ragequits pays
  out more than was paid in, unless a named Poseidon coincidence happens (section 6).

## 2. The chain, link by link

| Link | Proved (Lean) | Tested | Trusted |
|---|---|---|---|
| The statement says what is meant | Its internal consequences: outputs determined, one spend identifier per note, a spend moves at most the note's value, each unless two named openings collide; the tree model computes the library's tree (`TreeAgree`); eight wrong circuits are each refuted by the guarantee meant to catch it (`statement/PPStatement/Mutants.lean`) | - | Two drafts written by separate agent sessions without access to the circuit, and their review by further agent sessions |
| The Lean copy is the circuit text | - | Compared line by line with the pinned `.circom` files by agents (`docs/mirror-map.md`) | That comparison; no person repeated it |
| The copy satisfies the statement | `PP.Top.top : Holds H (WAcceptsOf Sat pathOf) CAccepts`. Soundness W1 to W5, C1, C2; completeness W7, C4; W7 for every stated depth from the true one up to 32 (`withdraw_complete_any_depth`). Outputs are determined by the inputs (`outputs_determined`, both circuits) | - | Lean kernel, three standard axioms |
| The theorem's constraints are the exported ones | `PP.Top.ExportEq` (definitional) | The copies have no lookups: shown by the export succeeding, not in Lean | CLean's Circom backend (not verified) |
| Exported file = deployed file | - | Semantic match, both circuits: same quadratic rows under a wire matching, same linear relations, every helper wire determined. A witness of the copy, projected, equals the deployed generator's witness in every entry, and its proof verifies under the deployed key | The comparison tool (self-tests reject each seeded difference) |
| Deployed file = pinned sources | - | Rebuild with Circom 2.2.0 and 2.2.1 is byte-identical for both `.r1cs` | - |
| Keys come from that file | - | `snarkjs zkey verify` OK for both final keys | The setup ceremony. The powers-of-tau file is not the one the release names, and no published hash exists for it |
| Verifier on chain = those keys | - | Deployed bytecode of both verifiers equals the release contracts compiled; all key constants present. ETH pool only | Solidity compiler |
| The verifier binds all eight public signals | - | All 9 input points valid and in the code; a real proof is accepted by the deployed `verifyProof`, and rejected with each signal +1, `context` included (read-only calls) | Groth16 does not let a seen proof be moved to other signals; knowledge soundness |
| The circuit's hash is the pool's hash | The copy's Poseidon reproduces the pool's first five mainnet roots (two inputs) and its first deposit leaf (three inputs): `PP/Vectors.lean`, kernel-evaluated | One input: 60 of 60 against the SDK's library | That agreement on these vectors means the same function |

## 3. What the theorem says

For the withdrawal circuit, with `H` the Poseidon the copy computes: whenever some assignment
satisfies every constraint, then for the private inputs of that assignment

1. the note's commitment climbs to the state root shown (W1), and its label to the ASP root shown
   (W2), along the path read off the siblings and index;
2. the nullifier hash shown is H1 of the note's nullifier (W3);
3. withdrawn amount ≤ note value as whole numbers, and the commitment shown is the change note
   (W4); the new nullifier differs from the old (W5);
4. and for every honest input (`statement/STATEMENT.md` defines honest) a satisfying assignment
   exists (W7).

The same for the commitment circuit (C1, C2, C4). No hypothesis about the hash is used: where
Poseidon collisions matter (what a Merkle path buys, double spends), the statement names the
colliding values instead of assuming there are none.

**Tree depths.** Guarantees 1 to 5 are proved for every depth value a proof can state. Honest
withdrawals are proved for every stated depth from the true one up to 32.

## 4. Assumptions that remain

Statement side: [`statement/ASSUMPTIONS.md`](statement/ASSUMPTIONS.md) (K1 to K11 contract facts
with file and line; S1 to S10; U1 to U7 what is not promised). Proof side:

| Class | What is assumed | Evidence |
|---|---|---|
| Hash | The theorem's hash is the hash the contracts and SDK compute (S7) | Section 2, last row |
| Tool | The exporter labels every input public; the deployed files have 6 public and 72 private inputs (withdraw), 2 and 2 (commitment). A label, no constraint; no theorem reads it | Projected witness and proof; on-chain signal test |
| Tool | The comparison tool is correct | Self-tests; the projected proof is a second route |
| Tool | The powers-of-tau file and the ceremony | `zkey verify`, `powersoftau verify` |
| Proof system | Signal binding tested; malleability and knowledge soundness trusted | `match/REPORT.md`, S3a |
| Contract | Depth signals at most 32 is enforced by the contract only (K4) | `PrivacyPool.sol:53`; section 5 |
| Tool | The copies have no lookups | Export fails on any lookup |

## 5. Observations

1. **The depth check passes 31 values above 32.** `LessEqThan(6)` on the depth and 32 accepts
   depths 0 to 32 and also p-31 to p-1 (p the field size). Tested on the deployed files: a real
   proof with depth p-1 is accepted by the deployed verifier contract (read-only call); 33, 64,
   p-32 are refused. **No effect:** the circuit uses the depth for nothing else, guarantees 1 to 5
   are proved for every depth, and the pool refuses any depth above 32 before it calls the
   verifier.
2. **One seeded bug the statement cannot tell apart, by design.** Removing the depth check
   (mutant w4, `PP/Mutants/MerkleNoDepth.lean`) violates no guarantee, for the reason above. All
   other mutants are caught: 6 of 6 on commitment, 11 of 12 on withdraw, each with a concrete
   accepted input that a named guarantee forbids.
3. **ASP tree.** A label equal to an inner node of the ASP tree would pass as "on the list". Not
   a collision; neither contract nor circuit excludes it; chance about 2^-190 if Keccak and
   Poseidon are unrelated (S2). A property of the design.
4. **The copy is not the deployed file.** The deployed files come from Circom `--O1`; the copy
   folds Poseidon's round constants differently. The link is the semantic match, a test.
5. **The copy's own witness generator for withdraw does not load** (a size limit of CLean's
   WebAssembly output). Witnesses for the copy came from a solver over its constraints
   (`tools/match-solve.py`). This limits one differential test, not the proof.

## 6. Conservation over many steps

Added after the statement was frozen, as new files only (`statement/PPStatement/Conservation*.lean`),
still without access to the circuit.

- **Proved** (`PPStatement.conservation_global`, `conservation_perDeposit`): for any hash and any
  circuit that has guarantees 1 to 4, 7 and 8 of the statement, over any sequence of deposits,
  withdrawals and ragequits that the Lean model of the pool executes from the empty pool: paid out
  ≤ paid in; every payout is charged to one deposit, and no deposit is charged more than its
  value; a withdrawal needs an ASP path for the label of the deposit it is charged to, to the
  latest ASP root; a ragequit is paid only for a deposit made by the caller. Each unless a named
  coincidence between values of the sequence happened: a Merkle-path event (S1), two openings of
  one commitment (S6), or two deposits with the same label (K8, ragequit clause only).
- **Joined with the top theorem.** `PP.Top.conservation_global` and
  `PP.Top.conservation_perDeposit` (`PP/Top/Conservation.lean`) apply these to the copy's
  soundness, so they hold for the copied circuits.
- **No guarantee was missing.** Conservation needed nothing beyond the frozen statement.
- **Not vacuous.** A wrong circuit without the range check creates money on the model (deposit 1,
  withdraw 2; `noRange_not_conserved`). A worked example (deposit 100, withdraw 40, ragequit 60)
  runs and charges the deposit exactly 100; after the ASP removes the label a further withdrawal is
  refused, and so is a second payout of a spent note.
- **Limits.** The pool model was transcribed from the Solidity by an agent, not derived mechanically (K rows, S4). It counts
  amounts: token transfers, the vetting fee, the relay's fee split and `windDown` are outside.
  That a verified proof comes from an accepted witness is Groth16 (S5a).

## 7. Not shown

- Anything about the Solidity contracts beyond the cited lines; the Entrypoint proxy; other pools
  and chains (only the ETH pool on mainnet was read).
- Privacy (zero knowledge), front-running beyond the signal-binding test, liveness.
- Exhaustive tests: every tested claim above is on chosen inputs.
