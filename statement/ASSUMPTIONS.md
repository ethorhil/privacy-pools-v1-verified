# Assumptions of the statement

Paths are relative to `packages/` of the pinned release (privacy-pools-core at the commit named in the README):
`PP` = `contracts/src/contracts/PrivacyPool.sol`, `ST` = `contracts/src/contracts/State.sol`,
`EP` = `contracts/src/contracts/Entrypoint.sol`, `WV`/`CV` =
`contracts/src/contracts/verifiers/WithdrawalVerifier.sol` / `CommitmentVerifier.sol`.

The statement (`PPStatement/Statement.lean`, `Holds`) has no hypothesis: it is about the two
circuits alone. The rows below are what turns it into a claim about the deployed system. The last
column is the class (C contract, H hash, T tooling, O other).

## Enforced by the contracts

| # | Fact | Where | Class |
|---|---|---|---|
| K1 | Every public signal of both proofs is below the field order `r`. | `WV:83-88,194-208`; `CV:71-72,174-180` | C |
| K2 | Withdraw: `stateRoot` is non-zero and one of the pool's last 64 roots. | `PP:56`; `ST:143-149,161-173` | C |
| K3 | Withdraw: `ASPRoot` equals the latest root the ASP posted; posted roots are non-zero. The contract checks who posts and nothing about the list behind the root. | `PP:59`; `EP:89-103,279-282` | C |
| K4 | Withdraw: both depth signals are at most 32. Nothing else checks them. The statement does not rely on this (D1 in `Statement.lean`); it is the one extra assumption decided in advance (D3). | `PP:53`; `ST:37` | C |
| K5 | Withdraw: `context = keccak256(abi.encode(withdrawal, SCOPE)) mod r`, where `withdrawal` is the processooor and its data and `SCOPE = keccak256(pool address, chain id, asset) mod r`; and the caller is `withdrawal.processooor`. | `PP:45,48`; `ST:89` | C |
| K6 | A nullifier hash is spent at most once; withdraw and ragequit share the spent-set. | `ST:64,123-129`; `PP:118,144` | C |
| K7 | The new commitment is inserted as a leaf. Every leaf is non-zero, below `r` and distinct; the depth stays at most 32. | `PP:121`; `ST:136-152` (zk-kit `InternalLeanIMT._insert`, `ref/InternalLeanIMT-2.0.0.sol:40-47`) | C |
| K8 | Deposit: the credited value is the amount after the Entrypoint's vetting fee and is below `2^128 - 1`; label `= keccak256(SCOPE, nonce) mod r` with a fresh nonce; leaf `= PoseidonT4(value, label, precommitment)` computed by the pool; one depositor stored per label. | `PP:90,93-95,98`; `EP:331-332` | C |
| K9 | Ragequit: the caller is the label's depositor, and `commitmentHash` is a leaf of the current tree. | `PP:135,141` | C |
| K10 | The pool pays exactly `withdrawnValue` to the processooor, exactly `value` to the ragequitter. In a relay the Entrypoint is the processooor and splits `withdrawnValue` between the recipient and the fee recipient, with a capped fee. | `PP:124,147`; `EP:151-169` | C |
| K11 | The state tree computes every node by the library call `PoseidonT3.hash([left, right])`; the SDK uses one two-input `poseidon` for the precommitment and for tree nodes. What these library functions compute is S7. | `ST:136-152` via zk-kit `lean-imt` 2.0.0, `ref/InternalLeanIMT-2.0.0.sol:67`; `sdk/src/crypto.ts:107,160` | C |

## Not enforced by any contract

| # | Fact | Why it is needed | Class |
|---|---|---|---|
| S1 | For the state tree, none of the three hash events of `MemberOrBreak` happens. Each is a Poseidon collision between named values: (a) the spent commitment, a three-input hash, equals a two-input hash of the tree; (b) a pair on the path hashes to a leaf, and every leaf is a three-input hash (K7, K8, W4); (c) two different pairs hash to the same node. | Turns W1 into "the spent note is a leaf of the pool's tree". | H |
| S2 | The posted ASP root is the LeanIMT root of a list `A` of approved deposit labels, and for `A` none of the three hash events of `MemberOrBreak` happens: (a) the spent label is the value of an inner node of `A`; (b) a pair on the submitted path hashes to an approved label, a two-input Poseidon preimage of a keccak output (K8); (c) two different pairs hash to the same node. Event (a) is not a collision, and neither the contracts nor a circuit can exclude it. A label is a keccak output the depositor cannot choose (K8) and an inner node is a Poseidon output, so if the two hashes are unrelated the chance is about (number of deposits) × (number of inner nodes) / `r`, at most about 2^-190; the ASP can also rule it out by a finite check of its own tree. The postman can post any non-zero root (`EP:95`), and the leaf list is off-chain. | Turns W2 into "the label is one of the approved labels" rather than "the label is a leaf or an inner node of the ASP tree". Found separately by both drafts of the statement and by a reviewing agent session. Not worded as "no label is a two-input hash output": almost every field element is one (a review of the drafts, point 2). | O |
| S3a | In the deployed withdrawal verifier every one of the eight public signals is really part of the instance. A check, pass or fail, made by the comparison in `match/`: (i) in the deployed verifying key, the input point of each public signal is not the point at infinity (necessary, not sufficient); (ii) a valid proof with `pubSignals[7]` (`context`) changed, given to `verifyProof` directly, is rejected, and the same for each other signal. The project's own tamper test does not show (ii) for `context`: the contract raises `ContextMismatch` before the verifier is called (`contracts/test/integration/Proofs.t.sol:287-289`; `PP:48-50,115`). | Stops a front-runner from reusing a pending proof with another recipient or fee: the contract ties the `Withdrawal` struct to `context` (K5), and only the proof system ties `context` to the proof. `context` occurs in no property of the statement. A test of the earlier, unsplit S3 on both deployed circuits was reported before the statement was frozen; (i) and (ii) are reported in `match/REPORT.md`. | T |
| S3b | Groth16 does not let someone who sees a valid proof produce a valid proof for other public signals (weak simulation extractability: proofs can be re-randomized, the statement cannot be changed). Reference: Baghery, Kohlweiss, Siim, Volkhov, ePrint 2020/811. Its conditions are not checked by this work. | The same guarantee as S3a. It does not follow from knowledge soundness (S5a): there the attacker never sees an honest proof; a front-runner does. | T |
| S4 | The root the contract stores is `imtRoot` of its leaf list, and its depth is `imtDepth` of the number of leaves. Proved for the Lean model of the insertion code (`treeAgree`, `TreeAgree.lean`). Assumed: the model `IMT.push` (`Contract.lean`) is a faithful transcription (made by an agent, not derived mechanically) of zk-kit `lean-imt` 2.0.0 `InternalLeanIMT._insert` (`ref/InternalLeanIMT-2.0.0.sol:40-83`), and the library hash is `H.h2` (S7). | Links the tree of the statement to the contract's insertion code. | C |
| S5a | Groth16 is knowledge sound: a proof the verifier accepts comes from a satisfying assignment that the prover knows. | The statement is about satisfying assignments; "the prover knows" on the page is this row. | T |
| S5b | The trusted setup was honest (at least one participant of each phase destroyed its secret). | Without it proofs can be forged whatever the circuit says. | T |
| S5c | The chain of files holds: the on-chain verifying keys belong to the proving keys, these to the deployed constraint files, these are what the circuit compiler made of the pinned circuit sources, and the Lean copy has the same satisfying assignments as the deployed constraint files. | The theorem is about the Lean copy. The comparison in `match/` checks the last link; the others are named in the final report with what was checked. | T |
| S6 | `OpeningsCollide` and `LeafCollides` (`Cross.lean`) do not happen for values an attacker can compute: Poseidon with two and three inputs is collision resistant. | Turns X1, X2, X4, X5 into unconditional readings. | H |
| S7 | The hash functions of the circuits (`H`) are the ones the contracts and the SDK compute, with the same argument order: on-chain, `poseidon-solidity` 0.0.5 `PoseidonT3` for tree nodes (K11) and `PoseidonT4` for the deposit leaf (`PP:98`); in the SDK, `poseidon` with one, two and three inputs (`sdk/src/crypto.ts:107,135,160`; `sdk/src/core/account.service.ts:1083`). | Without it the statement holds for a tree the pool never builds: S4, S1(b), X4, X5 and W7 speak about the pool's real leaves and roots only through it. Evidence asked of the proof, per hash. Two inputs: `CsvVector H k`, `k = 2 … 5`, the pool's first mainnet roots (`Vectors.lean`); they are proved for the copy's Poseidon (`PP/Vectors.lean`). Three inputs: `DepositVector` (`Vectors.lean`), the pool's first deposit, with three numbers read from the chain. One input: no safety property needs the link (X1 and X2 hold for any `h1`, and the contract never computes it; a mismatch would break wallet bookkeeping, `sdk/src/core/account.service.ts:1083`, not the pool); a comparison with the SDK's library on chosen inputs is asked for as a test. Further evidence in the sources, not run here: the fuzz property `contracts/test/invariants/fuzz/properties/PropertiesPoseidon.t.sol:36-46` compares the on-chain T3 and T4 with iden3 Poseidon; real-prover tests open leaves that the contract computed with `PoseidonT4` (`contracts/test/integration/IntegrationNative.t.sol:18,70`; `contracts/test/upgrades/EntrypointUpgrade.t.sol:295-373`). | H |
| S8 | Nobody but the owner learns a note's nullifier and secret: Poseidon is hard to invert (the precommitment is public at deposit, `PP:106`; the nullifier hash at spend), the secrets are unguessable, and a proof leaks nothing about its witness (zero knowledge). | "Only the owner can spend" rests on it: W1 and C1 say a witness exists, S5a that the prover knows it, and only this row that nobody else does. Whoever learns a victim's nullifier can also deposit a note with that nullifier and spend it, which blocks the victim's withdrawal and ragequit for good (K6). | H |
| S9 | The deployed pool, verifiers and libraries are the pinned sources compiled. The Entrypoint is upgradeable by its owner (`EP:36,307-308`), and the pool reads the ASP root through it (`PP:59`); so the rows that cite `EP` (K3, the vetting fee of K8, the relay of K10) hold for the implementation current at the pinned release, and the Entrypoint's owner is trusted like the ASP. | Every K row cites the sources, not the chain. | O |
| S10 | keccak-256 reduced mod `r` is collision resistant. | Distinct labels (`PP:93-95`; a repeated label would overwrite the stored depositor), distinct scopes (`ST:89`), and the tie between the `Withdrawal` struct and `context` (K5). | H |

## Conditions of the honest direction

W7 and C4 promise acceptance only under these conditions. They are hypotheses of the two
completeness properties (`Withdraw.lean`, `Commitment.lean`), chosen by the statement; none is a fact about
the circuit. `STATEMENT.md` repeats them next to guarantees 6 and 9.

| # | Condition | Applies to | Why an honest user meets it |
|---|---|---|---|
| U1 | Label, nullifier, secret, and for a withdrawal the new nullifier and new secret, are non-zero. | W7, C4 | Labels are keccak outputs (`PP:93`), secrets Poseidon outputs (`sdk/src/crypto.ts:69-97`); `getCommitment` refuses zeros (`sdk/src/crypto.ts:125-127`). `proveCommitment` has no such check (`sdk/src/core/commitment.service.ts:27-48`). |
| U2 | The note's value is below `2^128`. | W7, C4 | Deposits are at most `2^128 - 2` (K8); a change note is never larger than its parent. |
| U3 | The amount withdrawn is at most the note's value. | W7 | Otherwise the pool would pay more than the note holds. |
| U4 | The new nullifier differs from the spent one. | W7 | W5 requires it. |
| U5 | The note's commitment is a leaf of the state tree, and its label a leaf of the ASP tree; so both trees are non-empty. | W7 | That is what is being proved. |
| U6 | No node of either tree is zero (`NoZeroNode`): no leaf, no computed hash. | W7 | The pool refuses a zero leaf (K7); a hash is zero only by chance. The SDK fills unused sibling slots with zero, so a real zero sibling could not be told from filling (`sdk/src/crypto.ts:176-181`). |
| U7 | Both public depths are the true depths of the two trees, each at most 32. | W7 | The pool's tree never exceeds 32 (K7). Other depth values, from the true depth up to 32: `WithdrawCompleteAnyDepth`, a separate deliverable with a definite result (D2 in `Statement.lean`). |

## Noted while writing the statement, outside the two circuits

- A deposit precommitment `≥ r` is not rejected: uniqueness is checked on the raw `uint256`
  (`EP:324-326`), so two raw values with the same residue both pass. The pool
  model reduces such a value mod `r` before hashing (`PoolState.deposit` in `Contract.lean`).
  That `PoseidonT4` does the same on an input `≥ r` is a guess, not checked in the sources. No
  property of `Holds` depends on it; a result over the pool model does.
- The pool's balance must cover what it pays; otherwise only the transfer fails (`PP:124,147`).
- Relayed withdrawals need `withdrawnValue != 0` and a capped fee (`EP:139,141,157`); the circuit
  is not asked to enforce either.
- A ragequit proves no tree membership; the contract checks it (K9). A commitment
  proof can be valid for a note that was never deposited.
- The nullifier hash depends on the nullifier alone, not on the label or the pool. Two notes with
  the same nullifier share one spend identifier, so only one of them can ever be spent. The owner
  chooses the nullifier, so, as long as nobody else learns it (S8), this harms only the owner; W5
  excludes the one case a single proof can see.
- A naming inconsistency in the SDK: `getCommitment` fills its field `nullifierHash` with the
  precommitment hash (`sdk/src/crypto.ts:139`), while the docs, the rest of the SDK and the tests
  use `Poseidon(nullifier)` (`docs/docs/overview/core-concepts.md:26`;
  `sdk/src/core/account.service.ts:1083`; `contracts/test/integration/Utils.sol:222-236`). The
  statement follows `Poseidon(nullifier)` (W3, C2).
- Privacy: that a withdrawal cannot be linked to its deposit is a zero-knowledge property of the
  proof system and is not stated. The one part a relation can pin is in W3: the spend identifier
  is a different function of the note than the precommitment the deposit publishes.
- The statement says a witness exists for an accepted proof's public values; that the prover
  knows it is S5a.
- Conservation over many steps ("no money is created") is not a property of one proof. It is
  stated and proved over the pool model of `Contract.lean` (`PPStatement/Conservation.lean`,
  `PPStatement/ConservationProof.lean`), as an addition to the two circuit statements. It needs
  W1, W3, W4, C1, C2 and K1, K2, K6 to K10, S1, S4, S5a to S5c, S6, S7.
