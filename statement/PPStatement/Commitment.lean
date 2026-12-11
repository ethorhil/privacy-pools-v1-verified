import PPStatement.Basic

/-!
# The commitment proof (ragequit): what an accepted proof must imply

Public values in the order the contract reads them,
`contracts/src/contracts/lib/ProofLib.sol:119-123`. Private values: the SDK's prover input is
`{value, label, nullifier, secret}` (`sdk/src/core/commitment.service.ts:27-57`); `value` and
`label` are also public.

What the contract does, `contracts/src/contracts/PrivacyPool.sol:132-150`: it checks that the
caller is the depositor recorded for `label` (`:135`), verifies the proof (`:138`), checks that
`commitmentHash` is a leaf of the state tree (`:141`), spends `nullifierHash` (`:144`) and pays
`value` to the caller (`:147`). It relies on the proof to tie `value`, `label` and `nullifierHash`
to `commitmentHash`. Tree membership is checked by the contract, not by the proof.

The circuit enters as one relation `CAccepts pub w`, as in `Withdraw.lean`.
-/

namespace PPStatement

variable (H : Hashes)

/-- The four public signals, `ProofLib.sol:120-123`. -/
structure CommitmentPublic where
  /-- `[0]` must be a leaf of the state tree (`PrivacyPool.sol:141`). -/
  commitmentHash : F
  /-- `[1]` spent by the pool (`PrivacyPool.sol:144`). -/
  nullifierHash : F
  /-- `[2]` paid to the caller (`PrivacyPool.sol:147`). -/
  value : F
  /-- `[3]` its depositor must be the caller (`PrivacyPool.sol:134-135`). -/
  label : F

/-- Read the signal array as the contract does, `ProofLib.sol:137-166`. -/
def CommitmentPublic.ofSignals (s : Fin 4 → F) : CommitmentPublic := ⟨s 0, s 1, s 2, s 3⟩

/-- The private inputs that are not public: the note's nullifier and secret. -/
structure CommitmentWitness where
  nullifier : F
  secret : F

section Soundness

variable (CAccepts : CommitmentPublic → CommitmentWitness → Prop)

/-- C1. The public commitment is the commitment of the note with the public value, the public
label and the witness's nullifier and secret. Rules out a ragequit that pays a value, or uses a
label, other than the committed one (`X4` in `Cross.lean`). -/
def C1_Opens : Prop :=
  ∀ pub w, CAccepts pub w →
    pub.commitmentHash = commitment H pub.value pub.label w.nullifier w.secret

/-- C2. The public nullifier hash is the hash of that same nullifier. Rules out a ragequit that
leaves the note spendable by a later withdrawal (`X2` in `Cross.lean`). -/
def C2_NullifierOfNote : Prop :=
  ∀ pub w, CAccepts pub w → pub.nullifierHash = nullifierHash H w.nullifier

/-- Soundness of the commitment circuit: C1 and C2. -/
structure CommitmentSound : Prop where
  c1 : C1_Opens H CAccepts
  c2 : C2_NullifierOfNote H CAccepts

/-- C3. The two public outputs are determined by the witness, the value and the label. Follows
from C1 and C2 (`C3_of_C1_C2`). -/
def C3_OutputsDetermined : Prop :=
  ∀ pub pub' w, CAccepts pub w → CAccepts pub' w →
    pub.value = pub'.value → pub.label = pub'.label →
    pub.commitmentHash = pub'.commitmentHash ∧ pub.nullifierHash = pub'.nullifierHash

end Soundness

/-- C4. An honest depositor can always prove a note it holds: for any value below `2^128`
(`PrivacyPool.sol:90`; change notes never grow) and non-zero label, nullifier and secret, the
circuit accepts the note's public values. That the pool then pays is not claimed: it also checks
the depositor, the leaf and the spent-set (K6, K9).

Non-zero is the domain chosen for completeness, not a fact about the circuit: an honest label is
a keccak output (`PrivacyPool.sol:93`), honest nullifiers and secrets are Poseidon outputs
(`sdk/src/crypto.ts:69-97`), and `getCommitment` refuses zeros (`sdk/src/crypto.ts:125-127`). The
SDK's `proveCommitment` passes its inputs to the prover without that check
(`sdk/src/core/commitment.service.ts:27-48`); whether the circuit accepts a zero there is not
part of the statement. `2^128 - 1` is one value more than the pool's largest deposit. -/
def CommitmentComplete (CAccepts : CommitmentPublic → CommitmentWitness → Prop) : Prop :=
  ∀ v l n s : F, v.val < 2 ^ 128 → l ≠ 0 → n ≠ 0 → s ≠ 0 →
    CAccepts ⟨commitment H v l n s, nullifierHash H n, v, l⟩ ⟨n, s⟩

/-- C3 follows from C1 and C2. -/
theorem C3_of_C1_C2 {H : Hashes} {CAccepts : CommitmentPublic → CommitmentWitness → Prop}
    (h1 : C1_Opens H CAccepts) (h2 : C2_NullifierOfNote H CAccepts) :
    C3_OutputsDetermined CAccepts := by
  intro pub pub' w ha ha' hv hl
  refine ⟨?_, ?_⟩
  · rw [h1 pub w ha, h1 pub' w ha', hv, hl]
  · rw [h2 pub w ha, h2 pub' w ha']

end PPStatement
