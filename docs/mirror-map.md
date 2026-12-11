# Mirror map: Circom source line → Lean copy line

Sources: `upstream/privacy-pools-core/packages/circuits/circuits/` at the release tag
`v1.3.0`. One row per Circom line that declares or constrains something; comment and
blank lines are left out. "Differs" names every place where the copy is not a literal transcript,
with the reason.

## Conventions used in every copy

| Circom | CLean copy | Why |
|---|---|---|
| `component X = T(...); X.in <== e;` | `let X ← T.circuit e` (the expression is the component input) | CLean's Circomlib copies do this (`Clean/Circomlib/Comparators.lean`, `IsEqual`: `in[1] - in[0] ==> isz.in` becomes `IsZero.circuit diff`). Circom `-O1` removes such signal-to-signal equalities too. |
| `out <== X.out;` (signal from a component output) | the output field is `X`'s output variable | Same convention. No extra witness and no linear constraint. |
| `signal input a; signal input b; ...` | `structure Inputs` with fields in declaration order | Input variables are laid out in field order. |
| `signal output a; ...` | `structure Outputs` with fields in declaration order | |
| `Poseidon(1)` | `Circomlib.Poseidon.circuit params_t2` on `#v[x]` | CLean removed its `Poseidon1` wrapper; this is its documented one-input form (`Clean/Circomlib/Poseidon.md`). |
| `Poseidon(2)`, `Poseidon(3)` | `Circomlib.Poseidon.Poseidon2.circuit`, `Poseidon3.circuit` | Aliases of the generic circuit at `params_t3`, `params_t4`. |

## commitment.circom → `PP/Circuit/Commitment.lean`

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 9 | `template CommitmentHasher() {` | 64 | `def main (input : Var Inputs F) ...` | |
| 13 | `signal input value;` | 53 | `value : F` | |
| 14 | `signal input label;` | 54 | `label : F` | |
| 15 | `signal input nullifier;` | 55 | `nullifier : F` | |
| 16 | `signal input secret;` | 56 | `secret : F` | |
| 18 | `signal output commitment;` | 60 | `commitment : F` | |
| 19 | `signal output nullifierHash;` | 61 | `nullifierHash : F` | |
| 24 | `component nullifierHasher = Poseidon(1);` | 66 | `let nullifierHasher ← Circomlib.Poseidon.circuit params_t2 ...` | name is the component's output (convention) |
| 25 | `nullifierHasher.inputs[0] <== nullifier;` | 66 | `#v[input.nullifier]` | input signal is the expression (convention) |
| 28 | `component precommitmentHasher = Poseidon(2);` | 68 | `let precommitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit ...` | |
| 29 | `precommitmentHasher.inputs[0] <== nullifier;` | 68 | `#v[input.nullifier, ...]` | convention |
| 30 | `precommitmentHasher.inputs[1] <== secret;` | 68 | `#v[..., input.secret]` | convention |
| 33 | `component commitmentHasher = Poseidon(3);` | 70 | `let commitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit` | |
| 34 | `commitmentHasher.inputs[0] <== value;` | 71 | `#v[input.value, ...]` | convention |
| 35 | `commitmentHasher.inputs[1] <== label;` | 71 | `#v[..., input.label, ...]` | convention |
| 36 | `commitmentHasher.inputs[2] <== precommitmentHasher.out;` | 71 | `#v[..., precommitmentHasher]` | convention |
| 39 | `commitment <== commitmentHasher.out;` | 73 | `commitment := commitmentHasher` | convention |
| 40 | `nullifierHash <== nullifierHasher.out;` | 73 | `nullifierHash := nullifierHasher` | convention |

Order of the three Poseidon components is the Circom order (1, 2, 3), so their witnesses and
constraints are emitted in that order.

Not in the copy, and not part of the template: the `main` component and its public-input list
live in circomkit's `circuits.json` (`commitment`: pubs `value`, `label`). CLean's Circom
backend (`R1CS.lean:139`, `:210`) writes every circuit input as public (`nPrvInputs = 0`). The
comparison in `match/REPORT.md` accounts for this.

## merkleTree.circom → `PP/Circuit/MerkleTree.lean`

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 18 | `template LeanIMTInclusionProof(maxDepth) {` | 109 | `def main (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) ...` | `hn` is Num2Bits(maxDepth)'s side condition in CLean |
| 22 | `signal input leaf;` | 93 | `leaf : F` | |
| 23 | `signal input leafIndex;` | 94 | `leafIndex : F` | |
| 24 | `signal input siblings[maxDepth];` | 95 | `siblings : Vector F maxDepth` | |
| 25 | `signal input actualDepth;` | 96 | `actualDepth : F` | |
| 27 | `signal output out;` | 110 | return type `Expression F` | single output, no struct |
| 31 | `signal nodes[maxDepth + 1];` | 117 | state of `Circuit.foldlRange` | `nodes[0]` is `leaf`, `nodes[i+1]` is `next` of level i |
| 32 | `signal indices[maxDepth];` | 115 | `let indices ← ...` | alias of `indexToPath.out` (convention) |
| 36–39 | `component` arrays `siblingIsEmpty`, `hashInCorrectOrder`, `latestValidHash`, `poseidons` | 100–106 | names of the `let`s in `level` | `latestValidHash` is never used in the source; no counterpart |
| 44 | `component depthCheck = LessEqThan(6);` | 112 | `let depthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_seven_lt` | |
| 45 | `depthCheck.in[0] <== actualDepth;` | 113 | `(input.actualDepth, ...)` | convention |
| 46 | `depthCheck.in[1] <== maxDepth;` | 113 | `(..., .const (maxDepth : F))` | constant |
| 47 | `depthCheck.out === 1;` | 114 | `depthCheck === 1` | |
| 50 | `component indexToPath = Num2Bits(maxDepth);` | 116 | `let indices ← Circomlib.Num2Bits.circuit maxDepth hn input.leafIndex` | |
| 51 | `indexToPath.in <== leafIndex;` | 116 | argument `input.leafIndex` | convention |
| 52 | `indices <== indexToPath.out;` | 116 | `indices` | alias (convention) |
| 55 | `nodes[0] <== leaf;` | 118 | initial state `input.leaf` | alias (convention) |
| 58 | `for (var i = 0; i < maxDepth; i++) {` | 118 | `Circuit.foldlRange maxDepth input.leaf (level ...)` | body is `level` (100–107); `⟨501, ...⟩` is CLean's proof that each level has 501 cells, not a constraint |
| 60 | `var childrenToSort[2][2] = [ [nodes[i], siblings[i]], [siblings[i], nodes[i]] ];` | 103 | `c := #v[(node, siblings[i]), (siblings[i], node)]` | |
| 61 | `hashInCorrectOrder[i] = MultiMux1(2);` | 102 | `let hashInCorrectOrder ← Circomlib.MultiMux1.circuit 2` | |
| 62 | `hashInCorrectOrder[i].c <== childrenToSort;` | 103 | `c := ...` | convention |
| 63 | `hashInCorrectOrder[i].s <== indices[i];` | 103 | `s := indices[i]` | convention |
| 66 | `poseidons[i] = Poseidon(2);` | 104 | `let poseidon ← Circomlib.Poseidon.Poseidon2.circuit` | |
| 67 | `poseidons[i].inputs <== hashInCorrectOrder[i].out;` | 104 | argument `hashInCorrectOrder` | convention |
| 70 | `siblingIsEmpty[i] = IsZero();` | 105 | `let siblingIsEmpty ← Circomlib.IsZero.circuit` | |
| 71 | `siblingIsEmpty[i].in <== siblings[i];` | 105 | argument `siblings[i]` | convention |
| 74 | `nodes[i + 1] <== (nodes[i] - poseidons[i].out) * siblingIsEmpty[i].out + poseidons[i].out;` | 106 | `let next <== (node - poseidon) * siblingIsEmpty + poseidon` | new witness + constraint, as in Circom |
| 78 | `out <== nodes[maxDepth];` | 124 | `return out` | alias (convention) |

## withdraw.circom → `PP/Circuit/Withdraw.lean`

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 12 | `template Withdraw(maxTreeDepth) {` | 129 | `def main (maxTreeDepth : ℕ) (hn : 2^maxTreeDepth < BN254_PRIME) ...` | `hn` is Num2Bits(maxTreeDepth)'s side condition in CLean |
| 17–43 | 16 `signal input` lines, in this order | 103–118 | `structure Inputs`, same order | |
| 50–51 | `signal output newCommitmentHash; ... existingNullifierHash;` | 122–123 | `structure Outputs`, same order | |
| 56–60 | `component existingCommitmentHasher = CommitmentHasher();` + 4 input lines | 132–134 | `let existingCommitmentHasher ← PP.Commitment.circuit {...}` | convention |
| 61 | `signal existingCommitment <== existingCommitmentHasher.commitment;` | 135 | `let existingCommitment := ...commitment` | alias (convention) |
| 64 | `existingNullifierHash <== existingCommitmentHasher.nullifierHash;` | 162 | output field | alias; written at the `return` |
| 67–71 | `component stateRootChecker = LeanIMTInclusionProof(maxTreeDepth);` + 4 input lines | 138–140 | `let stateRootChecker ← PP.MerkleTree.circuit maxTreeDepth hn {...}` | convention |
| 73 | `stateRoot === stateRootChecker.out;` | 141 | `input.stateRoot === stateRootChecker` | |
| 76–80 | `component ASPRootChecker = ...` + 4 input lines | 143–145 | `let ASPRootChecker ← PP.MerkleTree.circuit maxTreeDepth hn {...}` | convention |
| 82 | `ASPRoot === ASPRootChecker.out;` | 146 | `input.ASPRoot === ASPRootChecker` | |
| 85 | `signal remainingValue <== existingValue - withdrawnValue;` | 148 | `let remainingValue <== input.existingValue - input.withdrawnValue` | new witness + constraint, as in Circom |
| 86–88 | `remainingValueRangeCheck = Num2Bits(128)`, `.in <== remainingValue`, `_ <== .out` | 149 | `let _ ← Circomlib.Num2Bits.circuit 128 ... remainingValue` | output discarded |
| 89–91 | `withdrawnValueRangeCheck = Num2Bits(128)` ... | 150 | `let _ ← Circomlib.Num2Bits.circuit 128 ... input.withdrawnValue` | |
| 94–96 | `component nullifierEqualityCheck = IsEqual();` + 2 input lines | 152 | `Circomlib.IsEqual.circuit (input.existingNullifier, input.newNullifier)` | CLean's IsEqual feeds `in[0] - in[1]` to IsZero, circomlib `in[1] - in[0]` (gadget census); not in our copy |
| 97 | `nullifierEqualityCheck.out === 0;` | 153 | `nullifierEqualityCheck === 0` | |
| 100–104 | `component newCommitmentHasher = CommitmentHasher();` + 4 input lines | 155–157 | `let newCommitmentHasher ← PP.Commitment.circuit {...}` | convention |
| 107 | `newCommitmentHash <== newCommitmentHasher.commitment;` | 161 | output field | alias |
| 108 | `_ <== newCommitmentHasher.nullifierHash;` | — | not referenced | the output is computed by the subcircuit and unused, as in Circom |
| 111 | `signal contextSquared <== context * context;` | 159 | `let _contextSquared <== input.context * input.context` | new witness + constraint |
