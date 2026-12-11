# statement: what the Privacy Pools v1 circuits are proved against

`PPStatement` is a Lean 4 package that states what an accepted withdrawal or commitment (ragequit)
proof guarantees. It imports only Mathlib, nothing from the proof or from CLean. The statement was
written by AI agent sessions from the contracts, SDK and protocol documents without sight of the circuit.

| File | What it holds |
|---|---|
| `STATEMENT.md` | The statement in plain English: guarantees, assumptions, limits |
| `ASSUMPTIONS.md` | Every assumption, with file and line in the contracts and SDK |
| `PPStatement/Statement.lean` | The statement itself, `Holds`, and the rule for instantiating it |
| `PPStatement/Basic.lean` | Field, hash parameters, the three note hashes |
| `PPStatement/Withdraw.lean` | The withdrawal proof: public values and what acceptance implies (W1 to W7) |
| `PPStatement/Commitment.lean` | The commitment proof (ragequit): what acceptance implies (C1 to C4) |
| `PPStatement/Cross.lean` | Consequences across proofs: one spend identifier and one value per note |
| `PPStatement/Tree.lean`, `Membership.lean` | The LeanIMT and its two membership theorems |
| `PPStatement/Contract.lean` | The pool contract and tree insertion as Lean models (context for the assumptions) |
| `PPStatement/TreeAgree.lean` | Proof that the modelled insertion builds the tree used in the statement |
| `PPStatement/Vectors.lean` | Test vectors from the contracts' own tests and mainnet data |
| `PPStatement/Mutants.lean` | Wrong circuits that the statement refuses |
| `PPStatement/HonestPath.lean` | The honest Merkle path consists of tree nodes |
| `PPStatement/Conservation*.lean` | No money is created over a sequence of calls: statement, proof, mutant, worked example |
| `ref/` | Unchanged copy of `InternalLeanIMT.sol` from `@zk-kit/lean-imt.sol` 2.0.0 (MIT, `ref/LICENSE-zk-kit`), cited by the contract model |

Build: it is built as a dependency of the root package (`lake build PPStatement` from the repo root).
