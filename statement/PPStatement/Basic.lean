import Mathlib

/-!
# Field, hashes, and the three note hashes

Source paths are relative to `packages/` of the pinned release of
`privacy-pools-core` unless they start with `docs/` (relative to the root
of that release).

Hashes are parameters (`Hashes`). Keccak-derived values (scope, label, context) are field elements
given from outside; the statement never computes them.
-/

namespace PPStatement

/-! ## Field -/

/-- The BN254 scalar field order.
`contracts/src/contracts/lib/Constants.sol:5-6`; verifier constant `r` in
`contracts/src/contracts/verifiers/WithdrawalVerifier.sol:26` and `CommitmentVerifier.sol:26`;
SDK `sdk/src/constants.ts` (`SNARK_SCALAR_FIELD`). -/
def SNARK_SCALAR_FIELD : ℕ :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- Field elements. Every public signal is one: the verifiers reject a signal `≥ r`
(`checkField`, `WithdrawalVerifier.sol:83-88,194-208`; `CommitmentVerifier.sol:174-180`).
The canonical integer of a field element `x` is `x.val` (`ZMod.val`), in `[0, r)`. -/
abbrev F := ZMod SNARK_SCALAR_FIELD

instance : NeZero SNARK_SCALAR_FIELD := ⟨by unfold SNARK_SCALAR_FIELD; norm_num⟩

/-! ## Hashes -/

/-- The three Poseidon instances the system uses, as abstract functions.
* `h1`: one input (PoseidonT2). Nullifier hash `poseidon([nullifier])`
  (`sdk/src/core/account.service.ts:1083,1674`; `docs/docs/overview/core-concepts.md:26`).
* `h2`: two inputs (PoseidonT3). Precommitment `poseidon([nullifier, secret])`
  (`sdk/src/crypto.ts:106-146`) and the LeanIMT node hash (zk-kit `InternalLeanIMT._insert`;
  SDK `new LeanIMT((a, b) => poseidon([a, b]))`, `sdk/src/crypto.ts:156-184`).
* `h3`: three inputs (PoseidonT4). Commitment `PoseidonT4.hash([value, label, precommitment])`
  (`contracts/src/contracts/PrivacyPool.sol:98`; `sdk/src/crypto.ts:135`). -/
structure Hashes where
  h1 : F → F
  h2 : F → F → F
  h3 : F → F → F → F

variable (H : Hashes)

/-- Nullifier hash `Poseidon(nullifier)`: the value the pool marks spent. The contract never
computes it (`State.sol:123-129` takes it from the proof); the SDK computes it as
`poseidon([nullifier])`, `sdk/src/core/account.service.ts:1083,1674`. -/
def nullifierHash (n : F) : F := H.h1 n

/-- Precommitment `Poseidon(nullifier, secret)`. `docs/docs/overview/core-concepts.md:25`,
`sdk/src/crypto.ts:106-108`. The contract receives it as `_precommitmentHash`,
`PrivacyPool.sol:85`. -/
def precommitment (n s : F) : F := H.h2 n s

/-- Commitment `Poseidon(value, label, precommitment)`. `docs/docs/overview/core-concepts.md:24`,
`PrivacyPool.sol:98`, `sdk/src/crypto.ts:135`. -/
def commitment (v l n s : F) : F := H.h3 v l (precommitment H n s)

end PPStatement
