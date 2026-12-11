# Privacy Pools v1 circuits: a formally verified copy

> [!WARNING]
> **Experimental work. Do not rely on it as an audit or as a security guarantee.** The
> specification that the proof is checked against was reviewed only by the repository owner, not
> by an expert in the protocol or in formal verification. If the specification misses or
> misstates a property, the proof says nothing about that property.

A line-by-line copy of the [Privacy Pools](https://github.com/0xbow-io/privacy-pools-core) v1
zero-knowledge circuits in [CLean](https://github.com/Verified-zkEVM/clean) (Lean 4), with a
machine-checked proof that the copy satisfies a specification written without access to the
circuit code, and evidence that the copy is the circuit deployed on Ethereum.

**Result.** For both deployed circuits, `withdraw` (tree depth 32) and `commitment` (used for
ragequit), the Lean copy satisfies every guarantee of the specification, with no extra hypotheses
and only Lean's three standard axioms. The copy's constraints match the deployed constraint files
after a named adjustment. No bug was found in the circuits. Details: [REPORT.md](REPORT.md).

**Who made this.** The specification, the Lean copy, the proofs and the comparison with the
deployed circuits were produced by AI agents (Anthropic's Claude models), run and directed by the
repository owner; the reviews along the way were also done by AI agent sessions. What the Lean
kernel checks is the proof. Nothing in the specification, the comparison scripts or the reports
has had an independent human audit. The owner set the scope, read the one-page plain-English
version of the specification and gave the go-ahead to freeze it.

## What is proved, tested and trusted

| | What | Where |
|---|---|---|
| **Proved** (Lean) | `PP.Top.top`: whenever the copy's constraints hold, the specification's guarantees hold (soundness), and honest inputs are accepted (completeness), for every tree depth from the true one up to 32. Outputs are determined by the inputs. Over any sequence of deposits, withdrawals and ragequits on a model of the pool contract, no more is paid out than was paid in, unless a named Poseidon collision occurs. | `PP/`, `statement/` |
| **Tested** | The copy and the deployed `.r1cs` files accept the same assignments of their common wires. The deployed files rebuild byte-identically from the pinned sources; the final proving keys verify against them; the on-chain verifier contracts carry those keys. | `match/`, `tools/` |
| **Trusted** | Groth16 and its trusted setup; Poseidon's collision resistance where the specification names it; CLean's compiler to `.r1cs`; the comparison tool in `tools/`; the Solidity contracts beyond the cited lines. | [REPORT.md](REPORT.md), section 4 |

The specification was frozen before the withdrawal circuit and the top theorem were proved against
it, and its definitions were not changed afterwards; conservation was added later as new files.

## Target

- Circuits: `privacy-pools-core` tag `v1.3.0` (`c312dcd58f6ad085204be61923c49f8065e4e9ae`),
  `packages/circuits/circuits/{commitment,merkleTree,withdraw}.circom`.
- Deployed: Ethereum mainnet, ETH pool, `Withdraw(32)` and `CommitmentHasher`.
- Lean `v4.35.0`, Mathlib `56a00585`, CLean `71cd9a32` (pinned in `lake-manifest.json`).

## Checking the proof

Install [elan](https://github.com/leanprover/elan). Then, from the repository root:

```bash
lake exe cache get
python3 tools/check-proof.py
```

The first command downloads the dependencies and prebuilt Mathlib. The second builds CLean, the
statement and the proof, and must print `axioms: 38 of 38 theorems checked, ok` and end with
`PASS`. It fails on any `sorry`, `axiom` declaration or kernel-check bypass in `PP/` and
`statement/PPStatement/`, and checks that every theorem listed in `PP/Axioms.lean` depends only on
`propext`, `Classical.choice` and `Quot.sound`, and that the statement imports nothing from the
proof or from CLean. Measured from a fresh clone on an 8-core laptop with 16 GB of memory and
other programs running: 1.5 minutes for the first command, 42 minutes for the second, up to about
8 GB of memory, about 9 GB of disk. The theorem to read is `PP.Top.top` (`PP/Top/Main.lean`);
`PP/Main.lean` defines how the copy instantiates the specification.

## Checking the comparison

One check needs no further downloads: export the copy's constraint files and compare their hashes
with the ones the comparison was run on (the first command compiles C code for a few minutes).

```bash
lake exe export_commitment build-artifacts/commitment
lake env lean --run PP/Export/Withdraw.lean build-artifacts/withdraw
shasum -a 256 build-artifacts/commitment/commitment.r1cs build-artifacts/withdraw/withdraw.r1cs
```

```
fd969372d1cd8934dbb99acc17457ba79e5897ae0ca6c18f9aede05b613a5412  build-artifacts/commitment/commitment.r1cs
9253bb07d4879859af2f163f858a323f21eaea52fc01a47d7c3fc9411b04669c  build-artifacts/withdraw/withdraw.r1cs
```

The rest needs the upstream release, Node.js packages, Circom and an Ethereum endpoint;
[`match/REPORT.md`](match/REPORT.md) lists the prerequisites and the command behind each result.

## Repository layout

| Path | Contents |
|---|---|
| [`REPORT.md`](REPORT.md) | Results link by link, assumptions, observations |
| [`statement/`](statement/) | The specification, a separate Lean package that imports only Mathlib; [`STATEMENT.md`](statement/STATEMENT.md) in plain English, [`ASSUMPTIONS.md`](statement/ASSUMPTIONS.md) |
| `PP/` | `Circuit/`: the copy of the three Circom templates with their proofs. `Main.lean`, `Top/`: the top theorem and the conservation result. Also determined outputs, mainnet hash vectors, one seeded bug, export programs, `Axioms.lean` |
| [`docs/mirror-map.md`](docs/mirror-map.md) | Every Circom line mapped to its Lean line |
| [`match/`](match/) | Comparison with the deployed circuits: [`REPORT.md`](match/REPORT.md), `results/`, test fixtures |
| `tools/` | `check-proof.py` and the comparison scripts (`match-*`) |

## Known limits

- The theorems are about the Lean copy. That the copy is the deployed circuit is tested, not
  proved; CLean's export to `.r1cs` and the comparison tool are trusted. That the copy follows the
  Circom text was checked line by line by agents, not by a person. That the copy's Poseidon is
  the pool's Poseidon is tested on vectors, not proved.
- Conservation is proved over a Lean model of the pool contract that an agent wrote from the
  Solidity; the Solidity code is not verified.
- Only the ETH pool on Ethereum mainnet was compared. Privacy, Groth16 and its setup are not
  covered. Every tested claim is on chosen inputs.
- `match/Mutants/Withdraw.lean`, a test fixture, contains one `sorry` (a length fact the export
  does not read). It is outside `PP/` and `statement/`, and no theorem uses it.
- The full list is in [REPORT.md](REPORT.md), sections 4, 5 and 7.

## License

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE). `PP/Circuit/` transcribes
circuits of [`privacy-pools-core`](https://github.com/0xbow-io/privacy-pools-core) (Copyright 2025
0XBOW LTD, Apache 2.0); `statement/ref/` holds an unchanged MIT-licensed file from zk-kit. CLean
and Mathlib are fetched at build time and not included.
