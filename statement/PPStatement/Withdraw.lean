import PPStatement.Basic
import PPStatement.Membership

/-!
# The withdrawal proof: what an accepted proof must imply

Public values in the order the contract reads them,
`contracts/src/contracts/lib/ProofLib.sol:20-28`. Private values as the SDK hands them to the
prover, `sdk/src/core/withdrawal.service.ts:82-125` (`prepareInputSignals`).

What the contract does with the public values, `contracts/src/contracts/PrivacyPool.sol:43-61,
110-129`: it checks `context`, the depth bounds, the state root and the ASP root itself, then
spends `existingNullifierHash`, inserts `newCommitmentHash`, and pays `withdrawnValue` to the
processooor. It relies on the proof for everything that links these values to a note already in
the tree. That link is W1 to W5 below.

## How the circuit enters

The circuit enters as one relation `WAccepts pub w`: "the withdrawal circuit's constraints are
satisfied by an assignment whose public signals are `pub` and whose private inputs give `w`" (`w`
is read off the inputs by `WAcceptsOf`, `Statement.lean`). Every
soundness property has the shape `∀ pub w, WAccepts pub w → …` with the witness explicit and no
`∃` over witnesses, so each property can be evaluated on a concrete assignment. The rule for how
the proof side must define `WAccepts` is in `Statement.lean`.

## How collisions are handled

No property has an "or some hash collision exists" escape: over a finite field such a collision
always exists, so the escape would make the property empty. Where a hash event is
unavoidable (tree membership, two openings of one commitment) the property names the colliding
values, taken from the witness and from the tree (`MemberOrBreak`, `OpeningsCollide`).
-/

namespace PPStatement

variable (H : Hashes)

/-- The eight public signals, `ProofLib.sol:21-28`. -/
structure WithdrawPublic where
  /-- `[0]` the commitment the pool inserts (`PrivacyPool.sol:121`). -/
  newCommitmentHash : F
  /-- `[1]` the nullifier hash the pool marks spent (`PrivacyPool.sol:118`). -/
  existingNullifierHash : F
  /-- `[2]` the amount the pool pays out (`PrivacyPool.sol:124`). -/
  withdrawnValue : F
  /-- `[3]` a state root; the pool checks it is one of its last 64 roots (`PrivacyPool.sol:56`). -/
  stateRoot : F
  /-- `[4]` the pool checks only `≤ 32` (`PrivacyPool.sol:53`). -/
  stateTreeDepth : F
  /-- `[5]` the pool checks it is the latest ASP root (`PrivacyPool.sol:59`). -/
  ASPRoot : F
  /-- `[6]` the pool checks only `≤ 32` (`PrivacyPool.sol:53`). -/
  ASPTreeDepth : F
  /-- `[7]` the pool checks it equals `keccak256(abi.encode(withdrawal, SCOPE)) % r`
  (`PrivacyPool.sol:48`). -/
  context : F

/-- Read the signal array as the contract does, `ProofLib.sol:42-107`. -/
def WithdrawPublic.ofSignals (s : Fin 8 → F) : WithdrawPublic :=
  ⟨s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7⟩

/-- The private inputs of a withdrawal, `withdrawal.service.ts:86-125`: the note being spent
(`existingValue, label, existingNullifier, existingSecret`), the secrets of the change note
(`newNullifier, newSecret`), and the two Merkle proofs.

The Merkle proofs appear here by their meaning only, as lists of hashing steps (`Step`): the SDK's
encoding (32 siblings padded with zeros, one index, `sdk/src/crypto.ts:156-184`) is not part of the
statement. `Statement.lean` says how the proof side reads a path off the circuit's inputs. -/
structure WithdrawWitness where
  existingValue : F
  label : F
  existingNullifier : F
  existingSecret : F
  newNullifier : F
  newSecret : F
  /-- The hashing steps from the spent note's commitment up to the state root. -/
  statePath : List (Step F)
  /-- The hashing steps from the label up to the ASP root. -/
  aspPath : List (Step F)

/-- The commitment of the note being spent. -/
def WithdrawWitness.spent (w : WithdrawWitness) : F :=
  commitment H w.existingValue w.label w.existingNullifier w.existingSecret

/-- The commitment of the change note for a given amount paid out: value
`existingValue - withdrawn`, the same label, the new nullifier and secret.
`sdk/src/core/account.service.ts:640-643,1091,1097`; `docs/docs/protocol/withdrawal.md:35-36`. -/
def WithdrawWitness.change (w : WithdrawWitness) (withdrawn : F) : F :=
  commitment H (w.existingValue - withdrawn) w.label w.newNullifier w.newSecret

section Soundness

variable (WAccepts : WithdrawPublic → WithdrawWitness → Prop)

/-- W1. The witness holds a note (value, label, nullifier, secret) whose commitment hashes up to
the public state root along the witness's path. Rules out withdrawing without a note of the pool.
With `stateRoot_leaf` below: the commitment is a leaf of the pool's tree, or a named hash event
happened. That the prover knows this witness is assumption S5a, not this property. -/
def W1_NoteInState : Prop :=
  ∀ pub w, WAccepts pub w → climb H.h2 (w.spent H) w.statePath = pub.stateRoot

/-- W2. The spent note's label hashes up to the public ASP root along the witness's path. Rules out
withdrawing a deposit the ASP has not approved. With `aspRoot_leaf` below: the label is a leaf of
the ASP's tree. -/
def W2_LabelApproved : Prop :=
  ∀ pub w, WAccepts pub w → climb H.h2 w.label w.aspPath = pub.ASPRoot

/-- W3. The published nullifier hash is the hash of the spent note's nullifier. Rules out spending
a note under a spend identifier of the prover's choice (and so, with the contract's spent-set,
spending it twice: `X1`, `X2` in `Cross.lean`). -/
def W3_NullifierOfNote : Prop :=
  ∀ pub w, WAccepts pub w → pub.existingNullifierHash = nullifierHash H w.existingNullifier

/-- W4. The amount paid out is at most the spent note's value, as integers, and the inserted
commitment is the commitment of the change note: the exact remainder, the same label, the new
nullifier and secret. Rules out paying out more than the note holds (also by field wrap-around),
a change note worth more than the remainder, and a change note under another label. -/
def W4_ChangeNote : Prop :=
  ∀ pub w, WAccepts pub w →
    pub.withdrawnValue.val ≤ w.existingValue.val ∧
    pub.newCommitmentHash = w.change H pub.withdrawnValue

/-- W5. The change note's nullifier differs from the spent note's. Rules out a change note that is
born spent. It does not promise that the change can be spent: the new nullifier may already be in
use on another note of the pool, and then only one of the two notes can ever be spent
(`ASSUMPTIONS.md`, "Noted"). `contracts/test/integration/Proofs.t.sol:150-166` expects proof
generation to fail when the two nullifiers are equal. The SDK has no such check of its own
(`sdk/src/core/withdrawal.service.ts:25-50`), so the failure arises while the proof is generated.
A circuit that fails W5 lets a user destroy their own change note; it lets nobody take funds. -/
def W5_FreshNullifier : Prop :=
  ∀ pub w, WAccepts pub w → w.newNullifier ≠ w.existingNullifier

/-- Soundness of the withdrawal circuit: W1 to W5.

There is no hypothesis on `stateTreeDepth` or `ASPTreeDepth`: W1 to W5 hold for every accepted
assignment, whatever depths it states (D1 in `Statement.lean`). No property says anything about
the two depth values themselves: the contract caps them at 32 (K4) and does not check them, and
no security meaning was found for them. `context` is bound by the contract
(`PrivacyPool.sol:48`) and by the proof system, not by this relation: see `ASSUMPTIONS.md`, S3a
and S3b. -/
structure WithdrawSound : Prop where
  w1 : W1_NoteInState H WAccepts
  w2 : W2_LabelApproved H WAccepts
  w3 : W3_NullifierOfNote H WAccepts
  w4 : W4_ChangeNote H WAccepts
  w5 : W5_FreshNullifier WAccepts

/-- W6. The two public outputs the pool acts on, the inserted commitment and the spent nullifier
hash, are determined by the witness and the amount paid out. Nothing is said about the other
public signals: the depths and the context are free here. Follows from W3 and W4
(`W6_of_W3_W4`). -/
def W6_OutputsDetermined : Prop :=
  ∀ pub pub' w, WAccepts pub w → WAccepts pub' w → pub.withdrawnValue = pub'.withdrawnValue →
    pub.newCommitmentHash = pub'.newCommitmentHash ∧
    pub.existingNullifierHash = pub'.existingNullifierHash

end Soundness

/-! ## The honest direction -/

/-- No node of the tree with leaves `L` is zero: no leaf, and no hash computed while building the
root. The pool's tree refuses a zero leaf (zk-kit `InternalLeanIMT._insert`), and the SDK fills
the sibling list up to 32 entries with zeros after the real siblings
(`sdk/src/crypto.ts:176-181`), so in the prover's input a real zero sibling cannot be told from
filling. A hash output is zero only with negligible probability. -/
def NoZeroNode (h : F → F → F) (L : List F) : Prop :=
  (0 : F) ∉ L ∧ ∀ q ∈ imtPairs h L, h q.1 q.2 ≠ 0

/-- W7. An honest user can always withdraw. For

* a state tree `S` and an ASP tree `A`, both non-empty, of depth at most 32 (`State.sol:140`,
  `PrivacyPool.sol:53`), with no zero node (`NoZeroNode`);
* a note `(v, l, n, s)` whose commitment is a leaf of `S` and whose label is a leaf of `A`, with
  `v < 2^128` (deposits are below `2^128 - 1`, `PrivacyPool.sol:90`, and a change note is never
  larger than its parent) and `l, n, s` non-zero;
* any amount `x ≤ v`, any non-zero new nullifier `n' ≠ n`, any non-zero new secret, any context;

the circuit accepts the public values made of the two roots, the two true depths, `x`, the
context, the change note's commitment and the note's nullifier hash, with these private values
and some pair of Merkle paths. Rules out a circuit that no honest user can satisfy.

What W7 does not say. That the pool executes the withdrawal: the pool also needs a state root
among its last 64, the latest ASP root and an unspent nullifier hash (K2, K3, K6). That the
accepted Merkle inputs are the ones the SDK builds (`sdk/src/crypto.ts:156-184`): W7 says some
paths are accepted; `honestPath_nonzero` (`HonestPath.lean`) says the tree's own path qualifies,
and the project's real-prover tests cover the SDK's encoding. Other depth values than the true
ones: D2 in `Statement.lean`. `v < 2^128` allows one value more than the pool's largest deposit,
`2^128 - 2`.

Non-zero: an honest label is a keccak output (`PrivacyPool.sol:93`), honest nullifiers and secrets
are Poseidon outputs (`sdk/src/crypto.ts:69-97`), and `getCommitment` refuses a zero label,
nullifier or secret (`sdk/src/crypto.ts:125-127`). -/
def WithdrawComplete (WAccepts : WithdrawPublic → WithdrawWitness → Prop) : Prop :=
  ∀ (S A : List F) (R RA v l n s n' s' x ctx dS dA : F),
    imtRoot H.h2 S = some R → imtRoot H.h2 A = some RA →
    commitment H v l n s ∈ S → l ∈ A →
    NoZeroNode H.h2 S → NoZeroNode H.h2 A →
    v.val < 2 ^ 128 → x.val ≤ v.val → n' ≠ n →
    l ≠ 0 → n ≠ 0 → s ≠ 0 → n' ≠ 0 → s' ≠ 0 →
    dS.val = imtDepth S.length → dA.val = imtDepth A.length →
    imtDepth S.length ≤ MAX_TREE_DEPTH → imtDepth A.length ≤ MAX_TREE_DEPTH →
    ∃ statePath aspPath,
      WAccepts
        ⟨commitment H (v - x) l n' s', nullifierHash H n, x, R, dS, RA, dA, ctx⟩
        ⟨v, l, n, s, n', s', statePath, aspPath⟩

/-- W7 for every depth an honest caller may pass: the same as W7 with each public depth allowed
to be any value from the true depth up to 32. Not a field of `Holds`, but a required deliverable
with a definite result: the proof side proves it or proves its negation (D2 in `Statement.lean`).
Honest callers do pass other depths: the upgrade test runs the real prover with depth 11 for a
one-leaf ASP tree and expects the relay to succeed
(`contracts/test/upgrades/EntrypointUpgrade.t.sol:323-328,352-354,368`). It implies
`WithdrawComplete` (`WithdrawCompleteAnyDepth.toComplete`). -/
def WithdrawCompleteAnyDepth (WAccepts : WithdrawPublic → WithdrawWitness → Prop) : Prop :=
  ∀ (S A : List F) (R RA v l n s n' s' x ctx dS dA : F),
    imtRoot H.h2 S = some R → imtRoot H.h2 A = some RA →
    commitment H v l n s ∈ S → l ∈ A →
    NoZeroNode H.h2 S → NoZeroNode H.h2 A →
    v.val < 2 ^ 128 → x.val ≤ v.val → n' ≠ n →
    l ≠ 0 → n ≠ 0 → s ≠ 0 → n' ≠ 0 → s' ≠ 0 →
    imtDepth S.length ≤ dS.val → dS.val ≤ MAX_TREE_DEPTH →
    imtDepth A.length ≤ dA.val → dA.val ≤ MAX_TREE_DEPTH →
    ∃ statePath aspPath,
      WAccepts
        ⟨commitment H (v - x) l n' s', nullifierHash H n, x, R, dS, RA, dA, ctx⟩
        ⟨v, l, n, s, n', s', statePath, aspPath⟩

/-! ## What W1 to W5 give, proved here for every hash and every `WAccepts` -/

section Derived

variable {H} {WAccepts : WithdrawPublic → WithdrawWitness → Prop}

/-- W1 read against the pool's tree: for every leaf list `S` whose root is the public state root
(the contract checks that the root is one of its own, `PrivacyPool.sol:56`), the spent note's
commitment is a leaf of `S`, or the witness's path exhibits one of the three named hash events of
`MemberOrBreak`. For the state tree all three are collisions involving values the prover supplied:
its leaves are three-input hashes (`ASSUMPTIONS.md`, S1). -/
theorem stateRoot_leaf (h1 : W1_NoteInState H WAccepts) {pub : WithdrawPublic}
    {w : WithdrawWitness} (ha : WAccepts pub w) (S : List F)
    (hS : imtRoot H.h2 S = some pub.stateRoot) :
    MemberOrBreak H.h2 S (w.spent H) w.statePath :=
  membershipSound H.h2 S _ _ _ hS (h1 pub w ha)

/-- W2 read against the ASP's tree: for every leaf list `A` whose root is the public ASP root, the
label is a leaf of `A`, or the path exhibits a named hash event. For the ASP tree, event (a),
"the label is the value of an inner node", is not a collision: see `ASSUMPTIONS.md`, S2. -/
theorem aspRoot_leaf (h2 : W2_LabelApproved H WAccepts) {pub : WithdrawPublic}
    {w : WithdrawWitness} (ha : WAccepts pub w) (A : List F)
    (hA : imtRoot H.h2 A = some pub.ASPRoot) :
    MemberOrBreak H.h2 A w.label w.aspPath :=
  membershipSound H.h2 A _ _ _ hA (h2 pub w ha)

/-- W6 follows from W3 and W4. -/
theorem W6_of_W3_W4 (h3 : W3_NullifierOfNote H WAccepts) (h4 : W4_ChangeNote H WAccepts) :
    W6_OutputsDetermined WAccepts := by
  intro pub pub' w ha ha' hx
  refine ⟨?_, ?_⟩
  · rw [(h4 pub w ha).2, (h4 pub' w ha').2, hx]
  · rw [h3 pub w ha, h3 pub' w ha']

/-- The subtraction in W4 is exact: the change value plus the amount paid out is the spent value,
as integers, with no wrap-around. -/
theorem change_exact (v x : F) (h : x.val ≤ v.val) : (v - x).val + x.val = v.val := by
  rw [ZMod.val_sub h]; omega

/-- Conversely (the other usual form of W4): a remainder `rest` with `rest + x = v` as integers is
`v - x`, and `x ≤ v`. So the two forms of W4 say the same. -/
theorem rest_unique (v x rest : F) (h : rest.val + x.val = v.val) :
    rest = v - x ∧ x.val ≤ v.val := by
  refine ⟨?_, by omega⟩
  have hlt : rest.val + x.val < SNARK_SCALAR_FIELD := h ▸ ZMod.val_lt v
  have : (rest + x).val = v.val := by rw [ZMod.val_add_of_lt hlt, h]
  exact eq_sub_of_add_eq (ZMod.val_injective _ this)

/-- Full withdrawal: paying out the whole value leaves a change note of value 0. -/
theorem change_full (w : WithdrawWitness) :
    w.change H w.existingValue = commitment H 0 w.label w.newNullifier w.newSecret := by
  simp [WithdrawWitness.change]

theorem WithdrawCompleteAnyDepth.toComplete (h : WithdrawCompleteAnyDepth H WAccepts) :
    WithdrawComplete H WAccepts := by
  intro S A R RA v l n s n' s' x ctx dS dA hS hA hc hl zS zA hv hx hn l0 n0 s0 n'0 s'0 hdS hdA
    bS bA
  exact h S A R RA v l n s n' s' x ctx dS dA hS hA hc hl zS zA hv hx hn l0 n0 s0 n'0 s'0
    (by omega) (by omega) (by omega) (by omega)

end Derived

end PPStatement
