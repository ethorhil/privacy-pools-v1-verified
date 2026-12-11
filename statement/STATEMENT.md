# The statement in plain English

This is the statement the Privacy Pools v1 circuits are proved against. It was written from the
contracts, the SDK, the protocol documents and standard property lists by AI agent sessions, as
two separate drafts that were then merged and reviewed. None of these sessions had access to the
circuit sources.
Lean: `PPStatement/Statement.lean` (`Holds`).

**Terms.** H1, H2, H3 are Poseidon with one, two and three inputs.
Spend identifier ("nullifier hash") = `H1(nullifier)`. Precommitment = `H2(nullifier, secret)`.
Note commitment = `H3(value, label, precommitment)`. (The SDK's `getCommitment` puts the
precommitment in a field it calls `nullifierHash`; the statement follows the contracts' tests and the SDK's
recovery code, which use `H1(nullifier)`.)

## What an accepted proof guarantees

Each line says that private values with the stated property exist. That the prover knows them is
a property of Groth16 (S5a). That nobody else knows them is an assumption about Poseidon and the
wallet (S8). Neither is proved here.

Withdrawal proof:

1. **The note is in the state tree.** There are a value, label, nullifier and secret whose
   commitment has a Merkle path to the state root shown. (W1)
2. **The label is in the ASP tree.** That same label has a Merkle path to the ASP root shown. (W2)
3. **One spend identifier.** The nullifier hash shown is H1 of that note's nullifier. (W3)
4. **One-step accounting.** Old note value = amount withdrawn + change value, in ordinary whole
   numbers with no wrap-around. The commitment shown is exactly the change note: that change
   value, the same label, the new nullifier and secret. (W4)
5. **The change has a different nullifier from its parent.** (W5) This does not promise the
   change can be spent: if its nullifier is also used on another note, only one of the two can.
6. **Honest withdrawals can be proved.** For a note in the state tree whose label is in the ASP
   tree, any amount up to its value and any context, the circuit accepts. Honest means, by the
   statement's choice: value below 2^128; new nullifier differs from the old; label, nullifiers
   and secrets non-zero; no tree node is zero; both trees at most 32 deep; the true tree depths
   stated. (W7)

Ragequit (commitment) proof:

7. **The commitment opens.** The commitment shown is H3 of the value shown, the label shown and
   H2 of some nullifier and secret. (C1)
8. **Same spend identifier.** The nullifier hash shown is H1 of that nullifier. (C2)
9. **Honest ragequits can be proved**: the circuit accepts for a value below 2^128 and non-zero
   label, nullifier and secret. (C4)

Proved from 1 to 9 for any hash function: given the note, the amount and the new secrets, the
two outputs the pool acts on are determined; two spends of one note (withdrawal or ragequit) show
the same nullifier hash, and a spend of a leaf moves at most the value hashed into it, each
unless two named openings of one commitment collide under Poseidon (S6).

## Tree depths, decided on purpose

A withdrawal proof states a depth for each tree. The contract only checks that it is at most 32.

- **1 to 5 hold whatever depths a proof states**, also above 32. The proof must deliver that.
- **6 is for the true depths.** The Privacy Pools project's own tests also pass larger ones (11
  for a one-leaf tree). So the proof must also deliver a definite answer for every depth from the
  true one up to 32: proved, or refuted by a concrete input. The answer is
  `WithdrawCompleteAnyDepth`, proved in `PP/Top/Withdraw.lean`
  (`PP.Top.withdraw_complete_any_depth`).
- **"Depth at most 32" is the one extra assumption allowed for 1 and 2**, and only on evidence
  that the circuit needs it; a hard proof is not evidence. The pool refuses deeper proofs anyway,
  so nothing would be lost on chain, but the report would then say that the circuit leans on that
  contract check.

## What a Merkle path buys

- **State tree.** The note is a leaf of the pool's tree, unless one of three Poseidon
  coincidences between named values happens: its commitment (an H3 output) equals an inner node
  (an H2 output); an H2 output on the path equals a leaf; two different pairs have the same H2
  output. Assumed not to happen (S1).
- **ASP tree.** The label is on the ASP's list, unless: (a) the label itself equals an inner node
  of the ASP tree; (b) the label and some partner value hash to a listed label; (c) two different
  pairs have the same H2 output. Case (a) is not a collision, and neither contract nor circuit
  excludes it. A label is a Keccak output the depositor cannot choose, and an inner node is a
  Poseidon output, so if the two hashes are unrelated the chance is at most about 2^-190; the ASP
  can also test its tree for it. Assumed not to happen (S2).
- **"Approved"** means only: on the list behind the latest ASP root. The contract checks who
  posts and that the root is non-zero (`Entrypoint.sol:89-103`), never the list.

## What is assumed about the contracts (full list: `ASSUMPTIONS.md`)

- The state root is one of the pool's last 64 roots; the ASP root is the latest one posted
  (`PrivacyPool.sol:56,59`). The eight and four public values are in the contract's order, each
  below the field size (`ProofLib.sol:21-28,120-123`; the verifier contracts).
- A nullifier hash is spent once, across withdraw and ragequit (`State.sol:123-129`).
- The context is the hash of the processor, its data and the pool's scope (pool address, chain,
  asset) (`PrivacyPool.sol:48`, `State.sol:89`).
- Every leaf is an H3 output made by the pool or checked by a proof, non-zero and distinct. A
  deposit's value is the amount after the vetting fee, at most 2^128 - 2
  (`PrivacyPool.sol:90,98,121`; `Entrypoint.sol:331-332`).
- The pool pays the amount withdrawn to the processor; the relay splits it between recipient and
  fee (`PrivacyPool.sol:124`; `Entrypoint.sol:151-169`).
- The circuits use the same Poseidon as the contracts and the SDK (S7). This is checked on real
  data: the pool's first roots for H2, its first deposit for H3 (`PPStatement/Vectors.lean`,
  `PP/Vectors.lean`).
- The deployed contracts are the pinned sources. The Entrypoint can be upgraded by its owner, who
  is trusted like the ASP (S9).

## What a valid proof does not promise

- **That recipient and fee cannot be swapped on a pending proof. Not proved by this work.** It
  rests on the contract's context check (K5), on a check of the deployed verifier by the comparison with
  the deployed verifiers (S3a; see `match/REPORT.md`), and on a property of Groth16 beyond the usual one (S3b). Spending twice is a
  different matter: the spent set stops it.
- That the transaction succeeds. The contract also needs: a recent state root, the latest ASP
  root, an unspent nullifier hash; for a relay a non-zero amount and a capped fee; for a ragequit
  the original depositor and a commitment that is in the tree now. A commitment proof can be
  valid for a note that was never deposited.
- That no money is created over many steps. One proof cannot say that. It is proved separately
  over a model of the contract (`PPStatement/Conservation.lean`,
  `PPStatement/ConservationProof.lean`), from 1, 3, 4, 7, 8 and the assumptions K1, K2, K6 to K10,
  S1, S4 to S7, beside the main proof.
- Privacy. Groth16 and the trusted setup (S5a to S5c). The Solidity contracts, including the
  tree code (the Lean model of it is proved to compute the tree used here; the model is a
  transcription made by an agent). Keccak (S10).
- Anything about the two depth values themselves.

## Three choices in the statement

1. **No "or a collision exists".** A guarantee that ends in "or some hash collision exists" is
   true of every circuit, because in a finite field a collision always exists. So every exception
   names the values that would have to collide.
2. **Different nullifier (5).** It is required, because the project's own test
   `Proofs.t.sol:150-166` expects proof generation to fail when the new nullifier equals the old
   one. If the circuit did not enforce it, that would be a finding: a user can ruin their own
   change note, nothing more.
3. **What "honest" means (6, 9).** Label, nullifiers and secrets are non-zero, and no tree node
   is zero, because the SDK fills unused sibling slots with zero.

The statement package carries eight wrong circuits, each refuted by the guarantee meant to catch it
(`PPStatement/Mutants.lean`).
