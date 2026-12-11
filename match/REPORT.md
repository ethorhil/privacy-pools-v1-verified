# Comparison with the deployed circuits: evidence

Every result below is **tested**, not proved, and says which file, command and output file it comes from.
Output files are in `match/results/`; scripts in `tools/`. Work files (downloads, builds, about 1 GB) are
in `match/work/` and are not in git. The output files are as the scripts wrote them, except that three header
lines had internal labels reworded (in `lean-mutants-commitment.txt` and `lean-mutants-withdraw.txt`).

Terms: "the deployed files" are the build files committed in the release; "the copy" is the Lean (CLean)
copy of the circuits and the files exported from it (`build-artifacts/`); "the statement" is the formal
statement in `statement/`.

Pinned release: `privacy-pools-core` v1.3.0 = `c312dcd58f6ad085204be61923c49f8065e4e9ae`, read from
`upstream/privacy-pools-core` (a clone of privacy-pools-core at v1.3.0; the location can be overridden with
the `UPSTREAM` environment variable). The committed build files are in `packages/circuits/build/`.

## Prerequisites for rerunning

The scripts in `tools/match-*` are the ones that produced `match/results/`. They are research scripts,
not a one-command pipeline. They expect:

- a clone of `privacy-pools-core` at `v1.3.0` in `upstream/privacy-pools-core` (or `UPSTREAM` set to its
  parent directory), with the committed build files;
- Node.js with `snarkjs@0.7.5`, `circomlib@2.0.5`, `circomkit@0.3.2` and `maci-circuits@2.5.0` installed in
  `match/work/deps`; Circom 2.2.0 or 2.2.1 for the rebuild; Python 3;
- the copy's exported files, from `lake exe export_commitment <dir>` and
  `lake env lean --run PP/Export/Withdraw.lean <dir>`;
- for the on-chain checks, a public Ethereum RPC endpoint (read-only calls).

Work files go to `match/work/`, which is not tracked.

## M1. Rebuild of the deployed `.r1cs` from the pinned sources: tested

**Reading.** `commitment.r1cs` and `withdraw.r1cs` rebuilt from the pinned `.circom` sources are
byte-identical (`cmp`) to the committed `build/{commitment,withdraw}/*.r1cs`, and so are the `.sym`
files, with Circom 2.2.0 and 2.2.1 alike, at Circom's default optimisation level (which is `--O1`) and
at `--O1` given explicitly. `--O0` and `--O2` do not reproduce them (different size and content).
**Inference:** the committed constraint files were made at `--O1`; `--O1` is therefore the
level to use for any later rebuild.

How the version was found: the committed `*.wasm` report version 2.2.0 (`getVersion` / `getMinorVersion` /
`getPatchVersion` = 2, 2, 0); the CI file `.github/workflows/circuits.yml` installs 2.2.1; the sources say
`pragma circom 2.2.0`. Both versions give the same `.r1cs`, so the question is moot for the constraint file.

- Circom built from source (`iden3/circom` tags `v2.2.0` = `9fd40a34`, `v2.2.1` = `9e5a950b`,
  `cargo build --release`, Mac arm64). Not downloaded as a binary.
- Build recipe copied from circomkit 0.3.2 (`dist/index-DrGy6aCV.mjs`, `compileCircuit` and `makeCircuit`)
  and `packages/circuits/src/index.ts`: main files `circuits/main/<name>.circom` with
  `component main {public[...]} = Template(params)`, flags
  `--sym --wasm --r1cs -p bn128 --inspect [--O<n>]`, `-l circomlib/circuits -l maci-circuits/circom`.
  circomkit itself was not run.
- npm packages: `circomlib@2.0.5`, `snarkjs@0.7.5`, `circomkit@0.3.2`, `maci-circuits@2.5.0`, installed
  with `npm` into `match/work/deps` and copied to `match/work/pp-core/node_modules`. The integrity
  hashes npm recorded equal those in the release's `yarn.lock` for all four. (The release's own
  `yarn install` was not used: its `yarn.lock` is a Yarn 1 file in a Yarn 4 project.)
- Commands: `tools/match-m1-rebuild.sh <circom> <tag> <default|O0|O1|O2>`, then
  `tools/match-m1-compare.sh`. Output: `match/results/m1-compare.txt`.
- sha256 of the deployed files: `commitment.r1cs` `3c93dfa4c519cf93...dac786`,
  `withdraw.r1cs` `c6eb70ebc6b9a5f3...cdbf357` (full values in the output file).

**Not matched: the witness generator `.wasm`.** The rebuilt `.wasm` files differ from the committed
ones (both circuits, both Circom versions; e.g. commitment 2,380,479 B for 2.2.0, 2,380,325 B for 2.2.1,
2,380,442 B committed). Strings in the file show the rebuilt module has exports at shifted function indices,
so the committed `.wasm` came from a Circom build with a slightly different witness runtime than both
tags. Reading: the witness generator is not byte-reproducible by either tag. Not explored further; it
does not affect M1 (the constraint file); the witness comparisons below use the committed `.wasm` as the deployed generator.

## M2. Which constraint file the final keys came from: tested

**Reading.** `snarkjs zkey verify build/<c>/<c>.r1cs ppot_0080_16.ptau trusted-setup/final-keys/<c>.zkey`
prints `ZKey Ok!` for both `commitment` and `withdraw`
(`match/results/m2-zkey-verify-ppot80.txt`). The `.r1cs` used is the committed `build/<c>/<c>.r1cs`, which M1
shows is byte-identical to the rebuild from the pinned sources. So: the final keys were made from these
constraint files and from contribution 80 of the Perpetual Powers of Tau (`ppot_0080_16`), plus the phase-2
contributions the verify output lists (three in each key: `innomaps-devops-140660679`, `NicoSerranoP-38594836`,
`wei3erHase-84595958`).

- With the Hermez `powersOfTau28_hez_final_16.ptau` (the file the release's `setup:*` scripts name), the
  `build/*/groth16_pkey.zkey` verify (control, `m2-control-build-zkeys.txt`) and `final-keys/*.zkey` do not
  (`INVALID: Invalid alpha1`, `m2-zkey-verify.txt`). Ptau-free check: the final zkeys' constraint coefficients
  and header counts are byte-identical to the `build/` zkeys' (`tools/match-m2-coef-compare.py`, output `m2-coef-compare.txt`).
- **The ptau file `ppot_0080_16.ptau`:** from
  `pse-trusted-setup-ppot.s3.eu-central-1.amazonaws.com/pot28_0080/ppot_0080_16.ptau`, 75,590,802 bytes, BLAKE2b-512
  `9532c6c04a213355...56971c3` (full value in `m2-ppot80.txt`), kept in `match/work/ptau-ppot80/`, used as data.
  **The hash of this file could not be checked against a published value:** the PSE `perpetualpowersoftau` page lists no hash for
  contribution 80 or for its derived `ppot_0080_NN` files. What stands in its place: `snarkjs zkey verify` ties
  the file to both final keys (a wrong file could not verify against them), and `snarkjs powersoftau verify`
  was run on it: the first run was stopped after 10 minutes without a result; the second run (about 49 minutes)
  printed `Powers of Tau Ok!` (`match/results/m2-ppot80-powersoftau-verify.txt`). Reading: the file is a
  consistent powers-of-tau accumulator with a valid contribution chain; it does not show that it is the PSE ceremony's file
  (no published hash exists to compare), which is what the final keys' `zkey verify` supports indirectly.
- The Hermez file came from a GitHub mirror (hash checked against snarkjs 0.7.5's README), because both
  official hosts answered 403 when tried. It is only used for the control.
- Scope: the verified link is final key to constraint file and phase-1 file. That the phase-1 file is the honest
  PSE ceremony output, and that the phase-2 ceremony was honest, is trusted, not checked here.

## M3. Verifier contracts: tested

1. **Release contracts carry the key in `final-keys`.** `snarkjs zkey export verificationkey` on
   `final-keys/<c>.zkey` equals `final-keys/<c>.vkey` (parsed JSON). `snarkjs zkey export
   solidityverifier` on the same zkey (snarkjs 0.7.5) gives a file that differs from
   `contracts/src/contracts/verifiers/{Withdrawal,Commitment}Verifier.sol` only in the contract name,
   `// forgefmt` comment lines and `uint` written as `uint256`. Output: `match/results/m3-release-verifier.txt`.
2. **Deployed code = release contracts.** Read-only (`eth_call`, `eth_getCode`; public node
   `ethereum-rpc.publicnode.com`, block 26,464,210 on 21 Nov 2026). The pool at
   `0xf241d57c6debae225c0f2e6ea1529373c9a9c9fb` (ETH pool, address from the release's
   `docs/docs/deployments.md`) returns, from `WITHDRAWAL_VERIFIER()` and `RAGEQUIT_VERIFIER()`,
   `0x022891f938ae7fdc8ab9ead0fbf50aba8c897d6d` and `0xa45aca8604a73d80c551faad6355a5c3a5565ec6`, equal to the
   addresses in the deployments file. The deployed runtime bytecode (1947 B and 1582 B) is **identical** to the
   release contracts compiled with solc 0.8.28, optimizer 10,000 runs, no via-IR, no metadata hash, EVM
   `shanghai` or `cancun` (`paris` and via-IR differ). Also, all 32 and 24 key constants of the vkeys
   (alpha, beta, gamma, delta, 9 and 5 IC points) occur as `PUSHn` immediates in the deployed code.
   Commands: `tools/match-m3-onchain.mjs`, `tools/match-m3-compile.mjs`; outputs
   `match/results/m3-onchain-constants.txt`, `m3-bytecode-compare.txt`.
   Scope: the ETH pool's verifiers; other pools were not queried. The entrypoint proxy was not
   examined.
   Names: the on-chain getter `RAGEQUIT_VERIFIER` is the verifier of the **commitment** circuit
   (`commitment.vkey`), `WITHDRAWAL_VERIFIER` that of `withdraw`.
   Not shown: that the compiled copy of Solidity is "correct"; it is the deployed code that is shown to equal it.

## M4. Constraint comparison tools: tested on the deployed files

`tools/match-r1cs-compare.py A.r1cs B.r1cs [--sym-a ..] [--sym-b ..] [--map-out ..]`; exit code 0 same,
1 different, 2 undecided. Its definition of "same", its method and its limits are in the file's docstring.
In short: identity on the interface wires (constant, outputs, public and private inputs); a bijection
on internal wires and on constraints such that each constraint matches up to swapping A and B and one
scale factor per side (C taking the product); a "SAME" is printed only after an exact check of the
found bijection. Different splits into A, B, C, merged constraints, extra helper wires are differences.

`tools/match-r1cs-selftest.py <r1cs> [seed]` shows the tool can fail. On the deployed
`commitment.r1cs` (output `match/results/m4-selftest-commitment.txt`): shuffled constraints and terms, swapped A/B,
scaled constraints, renumbered internal wires, and all together: SAME. One coefficient changed, one wire
replaced, one constraint dropped or duplicated, one extra term, only C scaled, and public outputs exchanged:
DIFFERENT, each with the first differing constraint printed. The same self-test on `withdraw.r1cs` (36,832
constraints, about 10 s per comparison, 110 s in all): all six SAME cases and all twelve mutants as expected
(`match/results/m4-selftest-withdraw.txt`). These results are for the final version of the tool.
Two defects were found by this self-test and fixed before these results: the constraint shape was not
symmetric under swapping A and B (a spurious DIFFERENT), and Python's `hash()` of an int is taken
modulo 2^61-1, so the power-of-two coefficients of the 128-bit sums collided (a spurious UNDECIDED).
Neither could have produced a false SAME, since SAME rests on the exact check. Only the shapes in the
self-test are covered: it does not show the tool finds a mapping for every pair of equal systems.

## Commitment: the copy's `commitment.r1cs` against the deployed one: tested; level "exact after adjustment"

Files: the export of the copy (`lake exe export_commitment`, source `PP/Circuit/Commitment.lean`),
`build-artifacts/commitment/commitment.{r1cs,wasm}` (sha256 `fd969372...` and `97a01699...`). Command:
`tools/match-pilot-commitment.sh match/work/copy-commitment`; output `match/results/m4-pilot-commitment.txt`.

1. **Strict (M4 as defined): DIFFERENT, not "exact".** The copy has 2202 wires and 2197 constraints, the deployed
   file 1542 and 1537; the copy lists all 4 inputs as public, the deployed file 2 public and 2 private.
2. **What differs, precisely** (each number from the output file):
   - Quadratic rows: 723 in each file, and after the same constants are substituted in both, 714 in each. They are
     equal under a wire bijection (exact check).
   - Linear rows: 1474 in the copy, 814 in the deployed file, written differently. The deployed file writes
     `0*0 = L`. The copy writes `L*1 = 0` and in addition keeps one explicit equality row per witness
     (`x = y`, 714 of them) that Circom's `--O1` has merged away.
   - After a reduction that does what `--O1` does (merge `x = y`, substitute `x = const`, rewrite rows as
     `0*0 = L`), applied to both files: the copy has 1462 rows and 1467 wires, the deployed file 1522 and 1527. The
     remaining 60 rows and 60 wires are in the deployed file only: they are the `ark[i].out[j]` wires of the three
     Poseidon hashers (27 in `commitmentHasher`, 20 in `precommitmentHasher`, 13 in `nullifierHasher`). Circomlib
     writes the round-constant addition as its own wire; the copy folds the constants into the next linear layer.
3. **Semantic comparison** (`tools/match-r1cs-semantic.py`; definition in its docstring): **EQUIVALENT UP TO HELPER
   WIRES.** 1460 internal wires are matched by value in honest witnesses of both generators (3 random inputs) and the
   match is then checked exactly: the 714 quadratic rows are equal under it; the 60 deployed-only wires are each
   determined by the common wires through the linear rows; with them eliminated, the linear relations among the
   common wires are the same (rank 748 in both, equal reduced row echelon forms). Reading: both files accept
   exactly the same assignments of the common wires (the interface wires and 1460 internal ones), and each extends
   in exactly one way to the helper wires of each file. This is **not** an identical file, and the deployed proving
   key does not apply to the copy's file.
4. **Run on the deployed keys.** The deployed wire vector built from the **copy's** witness (common wires from the
   copy, the 60 helpers solved from the verified linear rows) satisfies the deployed `.r1cs` and equals the deployed
   generator's own witness in all 1542 entries (inputs are 3 random draws; shown for the first). A Groth16 proof
   made from it with `final-keys/commitment.zkey` verifies with `final-keys/commitment.vkey` (`OK!`). The copy's
   own 2202-entry witness cannot be used as it stands (snarkjs: "Invalid witness length. Circuit: 1542, witness: 2202").
5. **Interface.** Wire order of the interface (constant, 2 outputs, `value`, `label`, `nullifier`, `secret`) is the
   same; the split public/private is not the same (4 public inputs in the copy, 2 public and 2 private in the deployed file). It is a property of how the keys are set up, not of the
   constraints; the semantic comparison does not look at it. A key generated from the copy's file would have 4 public
   inputs in addition to the 2 outputs, so its verifier would not be the deployed verifier.

What would remove the difference on the copy's side (not tried):
(a) the backend merging `x = y` rows and writing linear rows as `0*0 = L` (a change in CLean's compiler, which is
trusted, or a post-pass in the comparison tooling, which would then also be trusted); (b) for an identical file, the
Poseidon gadget would also have to emit the `ark` output wires, which changes the copy of the gadget; (c) the
backend's public/private split. This match supports the claim that the copy's Poseidon parameters equal circomlib's,
because the round constants are inside the matched linear relations and the S-box rows are equal; it
is a match at the level above, not an identical file.

Self-tests that the tools can fail: strict, `m4-selftest-*.txt`; semantic (`tools/match-r1cs-semantic-selftest.py`), `m4-semantic-selftest-commitment.txt`
(accepts renumbering, rewritten rows, a defined helper wire; rejects an undetermined helper wire, a dropped linear
row, a dropped quadratic row, a pinned wire; refuses a witness the system does not accept).

## Withdraw: the copy's `withdraw.r1cs` against the deployed one: tested; level "exact after adjustment"

Files: the export of the copy (`lake env lean --run PP/Export/Withdraw.lean <dir>`),
`build-artifacts/withdraw/withdraw.{r1cs,wasm}` (sha256 `9253bb07...`, `43970a48...`).

1. **The copy's `withdraw.wasm` is not a working witness generator.** `WebAssembly.validate` says false;
   `WebAssembly.Module` says "Compiling function #4 "$compute" failed: local count too large" (the 50,000-locals limit in
   CLean's README). `snarkjs wtns calculate` therefore cannot run it. Consequence: a differential test of the two generators
   is not possible for `withdraw`; the witnesses of the copy used below come from `tools/match-solve.py`, a hinted forward
   solver that reads only the copy's `.r1cs` (bit decompositions and `IsZero` inverses are its hints), not from the copy's
   generator. Every solved witness satisfies every row of the copy (checked in the tool and, for 3 of the 60, by `snarkjs
   wtns check`), and its two outputs equal the deployed generator's outputs for the same 78 inputs in 60 of 60 cases
   (`tools/match-withdraw-witnesses.sh`, output `withdraw-witnesses.txt`). That is evidence about the copy's constraints, not about its generator.
2. **Strict M4: DIFFERENT.** The copy has 53,086 wires and 53,018 constraints, the deployed file 36,901 and 36,832; the copy lists
   all 78 inputs as public (80 public signals with the 2 outputs), the deployed file 6 public inputs and 72 private.
3. **Semantic comparison: EQUIVALENT UP TO HELPER WIRES** (`tools/match-r1cs-semantic.py`, definition in its docstring;
   output `withdraw-semantic.txt`; 60 witness pairs from `tools/match-withdraw-inputs.mjs` in mode `path`: full-depth
   Merkle paths with random siblings, some zero, random index bits and 128-bit values, so that every level and every bit is
   exercised). Under exact checks: 35,063 internal wires are matched; the 17,442 quadratic rows of each file are equal after
   renaming; the linear relations among the common wires have equal reduced row echelon form (rank 17,631 in both); all 256
   wires of the copy and all 1,403 wires of the deployed file that have no counterpart are determined by the common wires.
   - The 1,403 deployed-only wires are all `ark[i].out[j]` wires: 640 in each Merkle tree's 32 Poseidon(2) hashers, and 27 + 27, 20 + 20,
     13 + 13 in the two commitment hashers. (Circomlib writes the round-constant addition as its own wire; the copy folds
     it into the next linear layer.)
   - The 256 copy-only wires are product wires: the copy writes `z = A*B` and a linear row for `z`, Circom writes one
     quadratic row `A*B = L`.
   - One wire is matched up to a constant factor: the inverse of `IsEqual(existingNullifier, newNullifier)`, which has the
     opposite sign in the two files (factor -1).
   - 8 wires (4 pairs) have equal values in every witness because `existingCommitmentHasher` and `newCommitmentHasher` take the same
     `label`; the pairing was found by search over the 16 pairings, the first passed every exact check.
   Reading: both files accept exactly the same assignments of the common wires (all inputs, both outputs, 35,063
   internal wires); each extends in exactly one way to the helper wires of each file. This is not an identical file, and the
   deployed proving key does not apply to the copy's file.
4. **Run on the deployed keys.** The deployed wire vector (36,901 entries) built from the **copy's** witness (common wires from the
   copy, helpers solved from the verified linear rows) satisfies the deployed `.r1cs` and equals the deployed generator's own witness in all
   36,901 entries (`tools/match-pilot-ourwitness.py`). A Groth16 proof made from it with `final-keys/withdraw.zkey` verifies with
   `final-keys/withdraw.vkey` (`OK!`; `withdraw-projected-proof.txt`). The copy's own 53,086-entry witness cannot be used
   as it stands (snarkjs: "Invalid witness length. Circuit: 36901, witness: 53086").
5. **Poseidon and public/private split.** The copy's Poseidon equals circomlib's: the semantic match now covers Poseidon with 1, 2 and 3 inputs
   inside the commitment hashers and the 64 Merkle Poseidon(2) hashers, with round constants inside the matched
   relations; it is a match at the level above "identical file". The public/private split (78/0 against 6/72) differs; it is a
   property of the setup, not of the constraints.

What was needed beyond the commitment comparison, and why it matters for reading the result: the semantic tool's matching had to be extended
(proportional wires, tied wires, reduction of the A and B sides of quadratic rows modulo the linear basis); each extension
only widens what is proposed, since every verdict of EQUIVALENT is the result of the exact checks in the docstring. The tool's
self-test (`m4-semantic-selftest-commitment.txt`: accepts renumbering, rewritten rows, a defined helper wire, a quadratic row split into a
product wire and a linear row; rejects an undetermined helper wire, dropped linear and quadratic rows, a pinned wire) was rerun
with every change; for `withdraw` (the deployed system with 60 witnesses) the self-test is in `m4-semantic-selftest-withdraw.txt`: the five cases that must come out EQUIVALENT do (identical, renumbered/shuffled/rescaled, a linear row replaced by a sum, a defined helper wire, a quadratic row split into a product wire and a linear row), and the mutants come out as expected (undetermined helper wire, dropped linear row, dropped quadratic row: DIFFERENT; coefficient changed: refused because the witness no longer satisfies; a wire pinned to a constant with one witness: DIFFERENT). It was run in two parts, because the first run stopped before its last case (tool bug in the pairing search, fixed; see the file).

## M5: the copy's own files: tested (commitment)

Files: the copy's `commitment.wasm` and `commitment.r1cs` (export of the copy, sha256 `97a01699...`, `fd969372...`). Setup:
**a test setup made for this comparison**, not the deployed key: `snarkjs groth16 setup` with `powersOfTau28_hez_final_16.ptau` (data), one
contribution with a fixed entropy string, `zkey verify` OK against the copy's `.r1cs`; the key has 6 public signals (2 outputs,
4 inputs: the copy has no private inputs). Command: `tools/match-m5-run.sh <copy wasm> <zkey> <vkey> in0.json
<outdir> in1.json`; output `match/results/m5-copy-commitment.txt`. Reading: an honest proof verifies; each of the 6 public
signals changed by +1 with the proof unchanged is rejected; exchanged proof points `pi_a`/`pi_c` rejected; proofs made from
a witness with an output entry changed (against its own and against the honest public signals) rejected; a proof from a
witness with the last internal entry changed rejected; a valid proof of other inputs presented with these public signals
rejected (and its own control verifies). In every tampered case a proof was produced and `snarkjs groth16 verify` printed
`Invalid proof`; the witness generator was never asked to refuse. The same harness on the **deployed** files and key:
`m5-baseline-deployed-commitment.txt`, same outcome (4 public signals there).
What this does not show: that the copy's verifier equals the deployed verifier (it does not: different key and 4
public inputs); the link to the deployed key is step 4 of the commitment comparison above (a proof from the copy's witness, in the deployed layout,
verifies under the deployed key).

## Lean-copy mutants, commitment: tested

Six seeded bugs in the **Lean copy** (not the compiled file), in `match/Mutants/Commitment.lean` (nothing under `PP/`).
It holds `honest`, a copy of `PP.Commitment.main`'s text with the proofs omitted, and `m1` to `m6`; each exports `.r1cs` and
`.wasm` through CLean's backend, as `PP/Export/Commitment.lean` does. **Check that `honest` is the copy:** its export is
byte-identical to the export of the copy (`commitment.r1cs` sha256 `fd969372...`, `.wasm` `97a01699...`).
So each mutant differs from the copy by the seeded edit alone (the honest export comes from
`lake env lean --run match/Mutants/Commitment.lean honest <dir>`).

| Mutant | Bug | Wires / constraints | Statement clause violated |
|---|---|---|---|
| m1 | `value` and `label` swapped in the commitment hash | 2202 / 2197 | C1 |
| m2 | precommitment hashes `nullifier` twice; `secret` never used | 2202 / 2197 | C1 |
| m3 | commitment is Poseidon(2) of value and precommitment: `label` dropped, wrong arity | 2100 / 2095 | C1 |
| m4 | nullifier hash is Poseidon of the `secret` | 2202 / 2197 | C2 |
| m5 | commitment takes `nullifier` where the precommitment belongs (precommitment computed, unused) | 2202 / 2197 | C1 |
| m6 | precommitment is Poseidon(3) of nullifier, secret and the constant 0: wrong arity and a constant | 2304 / 2299 | C1 |

Statement: `statement/PPStatement/Commitment.lean`: C1, an accepted public commitment equals
`commitment value label nullifier secret` = `h3 value label (h2 nullifier secret)`; C2, the public nullifier hash equals `h1 nullifier`
(definitions in `Basic.lean`), with `h1`, `h2`, `h3` the Poseidon on 1, 2, 3 inputs. The required values are computed independently of any circuit with the project's Poseidon
(`tools/match-statement-oracle.mjs`, maci-crypto).

Result (`tools/match-lean-mutants.sh`, output `match/results/lean-mutants-commitment.txt`, concrete values in
`lean-mutants-commitment-concrete.txt`), for three random inputs: with the mutant's own witness generator, each mutant's `.r1cs` **accepts**
(`snarkjs wtns check`, "FINISHED SUCCESSFULLY") an assignment whose public values `(commitmentHash, nullifierHash, value, label)` and
witness `(nullifier, secret)` violate the clause in the table, while the honest copy's `.r1cs` rejects the same assignment; the honest
control satisfies both clauses. The violation is a difference of the output from the statement's requirement for the same inputs, so no
statement-forbidden-but-accepted pair is a refusal by a generator. In all 18 mutant cases (6 mutants, 3 inputs) the public inputs of the
assignment are the given ones. Worked example (input 0): value, label, nullifier, secret as in the concrete file; the statement
requires `commitmentHash = 7292871726...3652`; mutant m1 accepts `1276349708...8631` for the same four inputs.
End to end: for each mutant a test setup, a proof of its assignment and verification with the mutant's own test key gives `OK!` (6 of 6), i.e. a
proof for public values that C1 or C2 forbids. No mutant is on the "no accepting input" list. Limits: the mutants are bugs of the kinds
swapped, repeated and dropped input, wrong arity and wrong constant, not an enumeration; they are Lean-source mutants of the
**commitment** copy only. Mutants of the compiled file (below) are a complement.

### Compiled-file mutants

"Forbidden by the statement" is not assessed in this subsection (the Lean-mutant runs above and below
do assess it). What is shown is the half that does not need it: for each seeded bug, a concrete accepted assignment whose public outputs are
wrong for its public inputs. Reference for "wrong": the honest witness of the copy for the same inputs, which equals the
deployed generator's witness (commitment comparison, step 4).

- **Determinism certificate** (`tools/match-mutants-verify.py`, output `r1cs-mutants-verify-copy-commitment.txt`): from the 4
  inputs alone, forward propagation determines all 2202 wires of the honest copy uniquely, and all 2197 rows hold. So
  the honest system accepts, for given inputs, exactly one pair of outputs. Any accepted assignment with other outputs is
  a difference from the honest system.
- **Mutants** (applied to the copy's compiled `.r1cs`, **not** to the Lean source; `tools/match-mutants.py`, output
  `r1cs-mutants-copy-commitment.tsv`, inputs and honest outputs in its header):
  - *Row dropped*, one at a time, all 2197 rows: **2197 of 2197** accept an assignment with the same inputs and a wrong
    output: 1580 change the first output (`commitment`), 617 the second (`nullifierHash`). None is on the "redundant
    constraint" list.
  - *One term removed from a linear row*, every term (3762 mutants): 2288 accept an assignment with a wrong output
    (forward solution of the mutant); for 1474 the solver found none. For those 1474 nothing follows: a removed term often
    leaves an unsatisfiable or pinned row, and the solver tries one perturbation per wire. This family is exploratory
    and is not "loosened constraints"; the list is in the tsv (`term ... none`).
  - Found assignments are produced by a solver that checks every row of the mutant. Independent check: for 15 randomly
    chosen drop mutants the mutant `.r1cs` and the assignment were written out and `snarkjs wtns check` accepts it with
    the mutant file and rejects it with the honest file (15 of 15). One end to end example: with a test setup for the mutant
    "row 1326 dropped", a proof of the wrong `commitment` for the four honest inputs verifies
    (`r1cs-mutant-end-to-end.txt`).
- Not done in this section: the audit's fixes as mutants (they concern Withdraw and the Merkle template, not `commitment`).

## Public signals are bound by the verifier (statement assumption S3): tested, both deployed circuits

Claim checked: on the deployed `commitment` and `withdraw` files and keys, every public signal (for `withdraw` this includes
`stateTreeDepth`, `ASPTreeDepth` and `context`) is bound by the verifier: a proof for one value does not verify for another.
Public signal order (from the `.sym` files): `commitment`: commitment, nullifierHash, value, label. `withdraw`:
newCommitmentHash, existingNullifierHash, withdrawnValue, stateRoot, stateTreeDepth, ASPRoot, ASPTreeDepth, context.

1. **Constraint files** (`build/*/*.r1cs`): each public wire occurs in at least one constraint term (one term for each depth
   signal, two for `context` and `withdrawnValue`).
2. **Final vkeys** (`tools/match-vkey-check.mjs`, output `match/results/signals-vkey-structure.txt`): `nPublic + 1` IC points
   (4+1 and 8+1); every IC point is non-zero; no relation `a*IC_i = +-b*IC_j` or `IC_i = +-k*IC_0` for a, b, k in 1..12
   (1824 and 8256 combinations tested). The check can fail: on a doctored vkey (`IC2 := 2*IC1`, `IC3` := zero point) it
   reports 6 relations and the zero point (`signals-vkey-control.txt`). Limit: only small relations can be searched; a relation with
   huge coefficients would need a discrete logarithm and is outside the test.
3. **Proofs** (`tools/match-m5-run.sh`, the deployed generator, final proving key, final vkey): for `withdraw` an honest proof
   verifies (inputs `inputs/withdraw/default.json`) and, with the proof unchanged, **each of the 8 public signals changed by +1 is
   rejected** (`signals-deployed-withdraw-tamper.txt`, together with four other tampered cases, all produced and rejected).
   For `commitment`: the same for each of the 4 signals (`m5-baseline-deployed-commitment.txt`).
4. **Verifier contract source** (`signals-verifier-source.txt`): in both `verifyProof` functions, `IC_{i+1}` is combined with
   `pubSignals[i]` for every i, and every `pubSignals[i]` passes `checkField` (value below the field modulus), so a value
   `x` and `x + r` are not both accepted. M3 shows the deployed bytecode is this contract compiled.
Not shown: that the Groth16 proof system is knowledge sound (trusted); that a proof exists only for honest witnesses (that is
the Lean theorem's job). The tamper tests change one signal at a time by +1; they are a test, not an enumeration.

## M5: the copy's own files: tested (withdraw)

Files: the copy's `withdraw.r1cs` (export of the copy, sha256 `9253bb07...`, same as `build-artifacts/withdraw`, 53018 constraints).
The copy's `withdraw.wasm` is invalid (WebAssembly 'local count too large'), so the witnesses are **not** from a generator of the copy:
they come from `tools/match-solve.py` (hinted forward solver over the copy's r1cs), from the same 78 input values as the deployed
generator's witness; each passes `snarkjs wtns check` on the copy's r1cs and its 2 outputs and 78 inputs equal the deployed
generator's (`match/results/withdraw-witnesses.txt`). Setup: **a test setup made for this comparison**, not the deployed key:
`groth16 setup` with `powersOfTau28_hez_final_16.ptau` (data), one contribution with a fixed entropy string, `zkey verify` OK against
the copy's `.r1cs`; the key has 80 public signals. Command: `tools/match-m5-run.sh <ours0.wtns> <zkey> <vkey> <ours0.wtns> <outdir>
<ours1.wtns>` (the script's `.wtns` mode); output `match/results/m5-copy-withdraw.txt`.
Reading: an honest proof verifies; each of the 80 public signals changed by +1 with the proof unchanged is rejected (80 of 80);
exchanged `pi_a`/`pi_c` rejected; proofs made from a witness with output entry 1 changed (against its own and the honest public signals)
rejected; a proof from a witness with the last internal entry (53085) changed rejected; a valid proof of other inputs presented
with these public signals rejected (its own control verifies). 85 tampered cases in all, each with a proof produced and
`Invalid proof` printed.
What this does not show: that the copy's key equals the deployed key (it does not; the link is the projected proof under the deployed key
in the withdraw comparison above), or anything about the copy's own witness generator (it does not validate). The tampered witnesses are
edits of the solver's witness, so these cases say that the copy's constraint system rejects them, not that a refusing generator exists.

## Lean-copy mutants, withdraw: tested

Twelve seeded bugs in the **Lean copy** (not the compiled file), in `match/Mutants/Withdraw.lean`: `honest` is the text of
`PP.Withdraw.main` at depth 32 with `PP.Commitment.main` and `PP.MerkleTree.main`/`level` called inline (proofs omitted; one `sorry`, the
constant-length proof of `foldlRange`, a Prop that the export does not read), each seeded step behind a flag of `Mut`. **Check that `honest` is
the copy:** its export is byte-identical to the export of the copy (`withdraw.r1cs` sha256 `9253bb07...`, and `withdraw.wasm`); so each mutant differs from the copy by its flag alone. Command: `lake env lean --run match/Mutants/Withdraw.lean
<name> <dir>` (about 30 s each). Driver: `tools/match-lean-mutants-withdraw.sh`; output `match/results/lean-mutants-withdraw.txt`.

| Mutant | Bug | Constraints | Statement clause | Result |
|---|---|---|---|---|
| w1 | nullifier inequality check removed (audit fix) | 53017 | W5 | accepts `newNullifier = existingNullifier` |
| w2 | range check of `remainingValue` removed | 52761 | W4 | accepts `withdrawnValue = existingValue + 1` |
| w3 | range check of `withdrawnValue` removed | 52761 | W4 | accepts `withdrawnValue = p - 1` |
| w4 | depth check removed in both Merkle templates (audit fix) | 52984 | none | accepts depth 1000; **no clause of W1 to W5 is violated** |
| w5 | `stateRoot === ...` removed | 53017 | W1 | accepts a wrong state root |
| w6 | `ASPRoot === ...` removed | 53017 | W2 | accepts a wrong ASP root |
| w7 | ASP tree leaf is the existing commitment, not `label` | 53018 | W2 | accepts a root of a path of the commitment |
| w8 | change note carries `existingValue` instead of `remainingValue` | 53018 | W4 | accepted outputs differ |
| w9 | change commitment hashes `existingNullifier` | 53018 | W4 | same |
| w10 | second output is the nullifier hash of the new note | 53018 | W3 | same |
| w11 | `remainingValue = existingValue + withdrawnValue` | 53018 | W4 | same |
| w12 | Merkle template starts from 0, not from `leaf` (both trees) | 53018 | W1, W2 | accepts a commitment not in the tree |

Statement: `statement/PPStatement/Withdraw.lean`, W1 to W5. The check of an assignment is computed independently of any circuit (`tools/match-withdraw-attacks.mjs`, project
Poseidon from maci-crypto): W1, W2 climb the path read off the inputs as `PP/Main.lean`'s `pathOf` does (a step per non-zero sibling, node on the
left when index bit is 0), W3 `h1`, W4 `withdrawn.val <= existing.val` and the change commitment, W5 inequality. For each mutant two seeded inputs
(an honest-shaped input with the one change named in the table, solved with `tools/match-solve.py` on the mutant's `.r1cs`): `snarkjs wtns check`
on the **mutant's** file says accepted, and the assignment violates the named clause; on the honest `honest` mutant (= the copy) both inputs
violate nothing. For w1 to w3, w5 to w7, w12 the solver finds no assignment for the copy's file with the same inputs (a solver failure, not a
decision procedure; the deployed generator was not asked). For w8 to w11 the inputs are valid for the copy, and the mutant's
public outputs are the ones the statement forbids.

**w4 (depth check, no clause violated):** with the depth check removed in both Merkle templates the system accepts depths such as 1000, and no
clause of W1 to W5 is violated: the statement says nothing about the depth signals, on purpose (D1 in
`statement/PPStatement/Statement.lean`), and the template's hashing does not read them. For this statement the depth check is
redundant; the contract checks `<= 32` itself (`PrivacyPool.sol:53`). The audit's Merkle-path fix (the other audit fix, one valid path
per leaf) is not a flag here: the copy has no separate constraint for it that can be dropped on its own.
What this does not show: the statement's other clauses (W6, W7, X*), the other Withdraw constraints dropped one at a time (the compiled-file
mutants exist only for commitment), or the Lean mutants as proof-side artefacts (no proof was run on them).

## Mutants from the reversal of the Oxorio audit's circuit fixes: partly done (read from the audit text; history missing)

The intended method is one mutant per audit fix, from the diff between the audited start (`56d5d48c`) and the audit's final commit (`8da36d5e`).
**That diff was not used:** the checkout of `privacy-pools-core` was a shallow clone of the release commit `c312dcd`, without the two audit
commits. What was used is the audit's text, `upstream/privacy-pools-core/audit/circuits_audit_oxorio.md`. Its fixed findings, and where each maps
onto the copy (v1.3.0, which is later than the audit's final commit):

| Finding (status) | Fix at the final commit (from the text) | Mutant on the copy |
|---|---|---|
| Unused `actualDepth` / depth signals (WARNING, fixed) | the depth signals get a constraint (the report suggests a square; the copy has `LessEqThan(6)` against `maxDepth`) | w4: both depth checks removed; the statement is silent (see above) |
| `newNullifier`/`newSecret` may equal the existing ones (WARNING, fixed) | a check in the template; the copy has `IsEqual(existingNullifier, newNullifier) === 0` | w1 |
| No check of `existingValue < 2^128` (WARNING, fixed) | a range check; **the copy has no standalone check of `existingValue`**: only the two 128-bit checks on `remainingValue` and `withdrawnValue` | none that removes a separate step; w2, w3 are the nearest |
| Unused output `precommitmentHash` of `CommitmentHasher` (INFO, fixed) | the output and its redundant constraint were removed | none: the reversal adds an alias of an existing wire, a tightening with no loosening |
| Unused commented signal (INFO, fixed) | a comment removed | none |
| Merkle leaf versus inner node, `Uninitialized main`, value checks after calculations (ACKNOWLEDGED), non-zero `withdrawnValue` (NO ISSUE) | no change | not applicable |

So with the audit text alone, every fix that maps onto the copy is already a mutant (w1, w4; w2/w3 for the value checks). Whether the audited start's code differs
from this reading (for example the exact shape of the earlier value check) cannot be settled without the two commits.

## Lean-copy mutants: which statement they were run against

The two output files above (`lean-mutants-commitment.txt`, 3 inputs per mutant; `lean-mutants-withdraw.txt`, 2 inputs per mutant) are from
runs against the frozen statement in `statement/`. Earlier runs against a version of the statement from before it was frozen, whose C1, C2
and W1 to W5 differ from the frozen ones only in comments, gave the same result lines.
Reading: commitment m1 to m6: every mutant's file accepts all three inputs, the copy's file rejects the same assignments, each assignment violates C1 (m1, m2, m3, m5, m6) or C2
(m4), the honest replica violates neither. Withdraw w1 to w12: w1 W5; w2, w3, w8, w9, w11 W4; w10 W3; w5, w12 W1 (w12 also W2);
w6, w7 W2; w4 (depth checks removed) accepts depth 1000 and violates no clause, which agrees with the statement's D1 (no property on the depth values). The mutants are
loosenings; W6 follows from W3 and W4, W7 (completeness) is not tested by loosenings.

## The pool's first deposit: `DepositVector` numbers (statement S7): tested (read-only Ethereum)

Command: `node tools/match-deposit-vector.mjs` (RPC `https://rpc.mevblocker.io`; only `eth_getCode`, `eth_getLogs`, `eth_call` and `eth_getTransactionReceipt`; nothing sent); output
`match/results/deposit-vector.txt`, read at head block 26465264. PrivacyPool ETH `0xf241d57c6debae225c0f2e6ea1529373c9a9c9fb` (deployments.md): first block with code 22153714
(bisection on `eth_getCode`); the `Deposited` event whose `_commitment` is the statement's `firstLeaf` (`PPStatement/Vectors.lean`, the CSV's `_index` 1):

- transaction `0x55693706fddd4130a3b07fefa274c0b7730281c37e48725aa6aa8e1b7dca4948`, block 22167294, log index 262, depositor `0x609fb8f19b28a76f12557a235c3e88f621267c36`, status success (called through the Entrypoint proxy `0x6818...6b46`);
- `_commitment` = 3614506223834404582640014491139761496223656995176678669594431606502209524866 (= `firstLeaf`);
- `_value` = 100000000000000000 (0.1 ETH);
- `_label` = 17257527664226596860182647181834562990452572441828453844295388934492155844989;
- `_precommitmentHash` = 11889966692262134972020329083932930476037458625636296518791906393061996740476.

Checks, computed with the project's Poseidon (maci-crypto, not the copy): Poseidon over three inputs of `[_value, _label, _precommitmentHash]` (that order) equals `_commitment`; the order
`[_label, _value, _precommitmentHash]` does not. `_label` equals `keccak256(abi.encodePacked(SCOPE, 1)) % r` with `SCOPE` read from the pool (nonce 1: the first deposit).
For `DepositVector H value label precommitment`: `value = 100000000000000000`, `label = 17257527664226596860182647181834562990452572441828453844295388934492155844989`,
`precommitment = 11889966692262134972020329083932930476037458625636296518791906393061996740476` (all below `r`, so no reduction). What this does not show: that the copy's `h3` computes this
(the proof side's equation); it shows the numbers and their order are the chain's.

## S3a (i) and (ii) on the deployed withdrawal verifier: tested, PASS

Verifier `0x022891f938ae7fdc8ab9ead0fbf50aba8c897d6d` (the pool's `WITHDRAWAL_VERIFIER()` returns it). Command: `node tools/match-s3a-onchain.mjs <proof> <public> final-keys/withdraw.vkey`; output
`match/results/s3a-deployed-withdrawal-verifier.txt`, block 26465270; only `eth_getCode`, `eth_call` (read-only; `verifyProof` is `view`).
- **(i) PASS.** The 9 IC points of the final key (`final-keys/withdraw.vkey`), as (x, y) constants, are all found in the deployed bytecode (M3 showed the same for all 32 constants of the key);
  none is the point at infinity (0, 0); each lies on `y^2 = x^3 + 3`. (Necessary, not sufficient, as S3a says; the search for small relations between IC points in the public-signal section above, 8256 combinations, found none.)
- **(ii) PASS.** A valid proof, made locally with the deployed circuit's generator and the final proving key (`inputs: match/work/wpilot/in0.json`), is given to the deployed contract's `verifyProof`
  directly: with its own 8 signals the contract returns `true` (control); for each `pubSignals[i]`, i = 0..7 (including `context`, i = 7, and both depths), that signal `+ 1` with the proof unchanged
  returns `false`. This is the direct call that the release's own test does not make for `context` (it stops at `ContextMismatch` first).
- **Relation to the public-signal checks above.** Items 2 and 3 there (vkey structure, `snarkjs groth16 verify` with the final vkey, each signal +1 rejected) are the same checks on the key file, not on the deployed
  contract: item 2 corresponds to S3a (i) (now on the deployed code too), item 3 to (ii) (now on the contract). Item 4 there (verifier source: `IC_{i+1}` with `pubSignals[i]`, `checkField` on every signal,
  M3 bytecode equality) is the reason the contract-level result is what the key-level one predicts. S3a (ii) says "and the same for each other signal": done, all 8.
- Not shown: weak simulation extractability (S3b, trusted), anything for a proof of other signals made by someone who holds a witness; the tamper is a test of +1 changes, not an enumeration.

## The copy's one-input hash against the SDK's Poseidon (statement S7): tested

Command: `tools/match-poseidon-one.sh build-artifacts/commitment/commitment.wasm <outdir>`; output `match/results/poseidon-one.txt`. SDK library: `maci-crypto` 2.5.0 `poseidon`
(`sdk/src/crypto.ts:2`, `package.json:55`; the copy of the pinned release in `match/work/pp-core` has the same version). 60 inputs: 11 edge values (0, 1, 2, 3, 12345, 2^64, 2^128, 2^253, r-1, r-2, (r-1)/2) and 49 seeded
pseudo-random values below r.
- (a) Lean level: `Specs.PoseidonOptimized.poseidon params_t2 #v[x]` (`match/Tests/PoseidonOne.lean`, evaluated with `lake env lean --run`) equals the SDK's `poseidon([x])` on 60 of 60.
- (b) The copy's constraint level: the `nullifierHash` output of the copy's `commitment.wasm` (the one-input hash `Circomlib.Poseidon.circuit params_t2 #v[nullifier]`), with `nullifier = x` and arbitrary other inputs, equals the SDK's on 60 of 60.
- Control: an altered SDK line is reported as a difference by the same comparison (2 differing lines, as expected).
This is a test on 60 inputs, not a proof of equality, and it covers one input only; the two- and three-input hashes are checked separately (the first-deposit numbers above and the CSV vectors).

## Depth signals on the deployed withdraw files: tested

Question: is `stateTreeDepth` / `ASPTreeDepth` = p-1 (also p-31) accepted by the deployed circuit and 33 rejected, other inputs honest? Command: `tools/match-depth-check.sh match/work/wpilot/in0.json
match/work/copy-withdraw/withdraw.r1cs match/work/depth` (base: one honest input, the deployed generator's, with only the depth replaced); output `match/results/depth-check-deployed.txt`. For each case: the deployed generator
(`withdraw.wasm`), the solver `tools/match-solve.py` on the deployed `build/withdraw.r1cs` and on the copy's `.r1cs` (each checked against every row), and, if accepted, a Groth16 proof with `final-keys/withdraw.zkey`,
`snarkjs groth16 verify` with `final-keys/withdraw.vkey`, and the **deployed** verifier's `verifyProof` by read-only `eth_call` (block of 21 Nov 2026, `0x0228...7d6d`).
Result (state tree only, ASP tree only, and both for p-1, p-31 and 33; r = the BN254 scalar field order):

| depth value | generator | deployed `.r1cs` | copy's `.r1cs` | `snarkjs verify` | deployed `verifyProof` |
|---|---|---|---|---|---|
| 0, 32 | accepted | accepted | accepted | OK | true |
| 33, 64 | refused | no assignment | no assignment | - | - |
| **p-1, p-30, p-31** (state, ASP, both for p-1 and p-31) | **accepted** | accepted | accepted | OK | **true** |
| p-32, p-33, (p-1)/2 | refused | no assignment | no assignment | - | - |

Reading: on every tested value, the depth check accepts exactly the values d with `(d + 31) mod r < 64`, that is `0..32` and `p-31..p-1`; both edges of each range (32 / 33 and p-31 / p-32) and one value
inside were tested, not every value. A real proof for depth p-1 on one or both trees, otherwise honest, verifies under the final key and is accepted by the deployed verifier contract (`true`); the same inputs are accepted by the copy's constraint system,
so the copy and the deployed file agree on this set (consistent with the semantic match). The cause is in the template: `LessEqThan(6)` decomposes `depth + 31` into 7 bits and wraps modulo r for `depth` in `p-31..p-1`. The
frozen statement is silent on the depth signals (D1) and w4 (depth check removed) was not separated from the copy by any clause; this shows the check being weaker than "<= 32", which the statement does not claim. What this does not show: what the pool does with such a value
(its own cap `<= 32`, K4, rejects it before the verifier; the pool was not called), and it is a test of chosen values, not of every field element. "no assignment" for the solvers means the forced assignment fails a row (the bit decomposition is unique),
and for 33 and 64 the failing row is the depth check's output row.
