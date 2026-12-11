import PPStatement.Cross

/-!
# The statement

`Holds H WAccepts CAccepts` is what the proof side must establish for the copied circuits. The
top theorem in `PP/Main.lean` has this proposition as its conclusion.

## The rule for instantiating it

The proof side supplies `H`, `Sat`, `pathOf` and `CAccepts`. The statement is only as good as
these, so they are fixed here:

1. `H.h1`, `H.h2`, `H.h3` are the functions that the copy's one-, two- and three-input Poseidon
   components compute. Whether that is proved from the copied components or assumed is recorded
   with the proof's assumptions; either way it is one function per input count, used for every
   occurrence. That these are also the functions the contracts and the SDK use (PoseidonT2, T3,
   T4, with the argument orders of `PrivacyPool.sol:98` and `sdk/src/crypto.ts:107,135,160`) is
   assumption S7 in `ASSUMPTIONS.md`; the proof side supports it by proving `CsvVector H k`
   for `k = 2 … 5` (the pool's first mainnet roots, two-input hash) and `DepositVector H …` (the
   pool's first deposit, three-input hash), both in `Vectors.lean`.

2. `WAccepts` is `WAcceptsOf Sat pathOf` (defined below), literally: the conclusion of the top
   theorem is `Holds H (WAcceptsOf Sat pathOf) CAccepts`.
   * `Sat pub i` means exactly: there is an assignment of every signal of the copied withdrawal
     circuit that satisfies every constraint, such that its eight public signals, in the order of
     `ProofLib.sol:21-28`, are `pub`, and its private inputs, by the names of
     `sdk/src/core/withdrawal.service.ts:112-117,120-123`, are the ten fields of `i` (a sibling
     input as the list of its entries in order). No other condition may be part of `Sat`. In
     particular none of the hypotheses of `WithdrawComplete` may be.
   * `pathOf : MerkleInput → List (Step F)` is one function, written down in `PP/Main.lean` and
     used for both trees. By its type it sees its tree's siblings, index and depth signal and
     nothing else: not the leaf, not the root, no other signal. Beyond the type: its definition
     mentions neither `H` nor any Poseidon, and it is computable. Computable means: Lean accepts
     the definition without `noncomputable`, there is no choice in its data, and it evaluates in
     the kernel on a concrete example that is kept as a theorem next to it. `Classical.choice`
     may show in `#print axioms` through proof terms of the instances it uses.

3. `CAccepts pub w` means exactly: there is an assignment of every signal of the copied commitment
   circuit that satisfies every constraint, whose four public signals, in the order of
   `ProofLib.sol:120-123`, are `pub`, and whose private inputs `nullifier` and `secret` are `w`.

4. The same `Sat`, `pathOf` and `CAccepts` are used for soundness and for completeness.

5. The top theorem is `Holds H (WAcceptsOf Sat pathOf) CAccepts` for the `H` of rule 1, with no
   hypothesis about `H` other than, if rule 1 is assumed and not proved, the equations that say
   what the copied Poseidon components compute. In particular no hypothesis that a hash is
   injective, collision free or never zero: over a finite field such a hypothesis is false, and a
   theorem under it says nothing. Every exception the statement allows is already written into it
   by name (`MemberOrBreak`, `OpeningsCollide`, `LeafCollides`). Any other hypothesis of the top
   theorem is a named assumption and a change to this statement. One such change is decided in
   advance: D3 below.

Why rule 2 is a definition and not prose. `WAcceptsOf` fixes how the witness is read off the
circuit's own inputs. A path function that could see `H`, the leaf and the root, or could choose,
could return some path that hashes from the leaf up to the root whenever one exists; over a
finite field one exists for almost every leaf and root, so W1 and W2 would hold for a circuit
that checks no membership. The type of `pathOf`, together with the ban on `H`, excludes that:
`freeRoot_fails_W1` and `freeASPRoot_fails_W2` (`Mutants.lean`) show, for every `pathOf`, that a
constraint system accepting the same inputs under two roots fails W1 or W2. The ban on `H` is
needed as well as the type, because a depth signal, or a sibling the circuit ignores, could carry
a root or a leaf into `pathOf`.

What the definition does not enforce, and a reader checks by hand: that `Sat`
and `CAccepts` are exactly "the copied constraints are satisfied" and add no condition (a `Sat`
that restates W1 to W5 on `i` would make soundness true by construction), and the two conditions
on `pathOf` beyond its type. `PP/Main.lean` is the file to read for that.

## Tree depths: what is delivered

The two depth signals are public. The contract checks that each is at most 32
(`PrivacyPool.sol:53`, K4) and uses them for nothing else. Three things are fixed here on
purpose.

* **D1, soundness for every depth.** W1 to W5 carry no hypothesis on the depth signals:
  `Holds.withdrawSound` is about every accepted assignment, whatever depths it states, also
  above 32. This is what the top theorem delivers.
* **D2, completeness for every depth an honest caller may pass.** W7 (`Holds.withdrawComplete`)
  is for the two true depths. Callers in the sources also pass larger ones: a real-prover test
  against mainnet state passes 11 for a one-leaf ASP tree and expects the relay to succeed
  (`contracts/test/upgrades/EntrypointUpgrade.t.sol:323-328,352-354,368`), and the SDK forwards
  whatever its caller supplies (`sdk/src/core/withdrawal.service.ts:106,108`). So next to the
  top theorem the proof side delivers a second theorem with a definite result: either
  `WithdrawCompleteAnyDepth H (WAcceptsOf Sat pathOf)` (`Withdraw.lean`), or its negation, from
  a concrete honest input that the circuit rejects. Which of the two it is goes into the
  report. It is not a field of `Holds`, because an honest caller can always pass the true depths.
* **D3, the one extra assumption decided in advance.** If the circuit's membership check is
  sound only for depth signals up to 32, D1 cannot be proved. Then, and only then, the top
  theorem may conclude `HoldsCapped H (WAcceptsOf Sat pathOf) CAccepts` (below): the same
  statement, except that W1 and W2 are claimed only for the proofs that pass the contract's depth
  check. W3, W4, W5 and everything else stay as in `Holds`. For the deployed pool it is as
  strong, because the pool acts on no other proof (`HoldsCapped.toHolds`). The price: the
  circuit's membership checks then lean on a contract check, K4 becomes an assumption of the
  soundness theorem, and the report says so. It takes
  evidence that the circuit needs it: an accepted assignment with a depth signal above 32 that
  violates W1 or W2, or an argument from the constraints that a reader can check. That the
  proof is hard is not evidence. No other weakening is decided in advance.

## What is not in `Holds`

That a proof accepted by the on-chain verifier comes from an assignment as in rule 2 or 3 (Groth16
knowledge soundness, the trusted setup, the match between the copy and the deployed constraint
files) is the proof side's trust model, not this statement. So is every fact about the contracts,
and so is the binding of `context`, which protects recipient and fee: `ASSUMPTIONS.md`.
-/

namespace PPStatement

/-! ## Rule 2 as definitions -/

/-- The Merkle inputs of one tree as the prover supplies them: the siblings, the index and the
depth signal. Nothing else. -/
structure MerkleInput where
  siblings : List F
  index : F
  depth : F

/-- The private inputs of the withdrawal circuit, by the SDK's names
(`sdk/src/core/withdrawal.service.ts:112-117,120-123`). -/
structure WithdrawInputs where
  label : F
  existingValue : F
  existingNullifier : F
  existingSecret : F
  newNullifier : F
  newSecret : F
  stateSiblings : List F
  stateIndex : F
  ASPSiblings : List F
  ASPIndex : F

/-- The witness of the statement, read off the circuit's inputs with one path function for both
trees. The path function sees its tree's siblings, index and depth signal only. -/
def WithdrawInputs.toWitness (pathOf : MerkleInput → List (Step F)) (pub : WithdrawPublic)
    (i : WithdrawInputs) : WithdrawWitness :=
  ⟨i.existingValue, i.label, i.existingNullifier, i.existingSecret, i.newNullifier, i.newSecret,
    pathOf ⟨i.stateSiblings, i.stateIndex, pub.stateTreeDepth⟩,
    pathOf ⟨i.ASPSiblings, i.ASPIndex, pub.ASPTreeDepth⟩⟩

/-- Rule 2: the only way to obtain `WAccepts` from the circuit. `Sat pub i` is "some assignment
of the copied constraint system with public signals `pub` and private inputs `i` satisfies every
constraint". -/
def WAcceptsOf (Sat : WithdrawPublic → WithdrawInputs → Prop)
    (pathOf : MerkleInput → List (Step F)) : WithdrawPublic → WithdrawWitness → Prop :=
  fun pub w => ∃ i : WithdrawInputs, Sat pub i ∧ w = i.toWitness pathOf pub

/-! ## The statement -/

/-- The statement: both circuits are sound and complete. -/
structure Holds (H : Hashes) (WAccepts : WithdrawPublic → WithdrawWitness → Prop)
    (CAccepts : CommitmentPublic → CommitmentWitness → Prop) : Prop where
  /-- W1 to W5. -/
  withdrawSound : WithdrawSound H WAccepts
  /-- W7. -/
  withdrawComplete : WithdrawComplete H WAccepts
  /-- C1 and C2. -/
  commitmentSound : CommitmentSound H CAccepts
  /-- C4. -/
  commitmentComplete : CommitmentComplete H CAccepts

namespace Holds

variable {H : Hashes} {WAccepts : WithdrawPublic → WithdrawWitness → Prop}
  {CAccepts : CommitmentPublic → CommitmentWitness → Prop}

/-- Everything the statement implies without further work on the circuit: both leaf-membership
readings, determined outputs for both circuits (the outputs the pool acts on), and the cross-proof
properties. -/
theorem consequences (h : Holds H WAccepts CAccepts) :
    (∀ pub w, WAccepts pub w → ∀ S, imtRoot H.h2 S = some pub.stateRoot →
      MemberOrBreak H.h2 S (w.spent H) w.statePath) ∧
    (∀ pub w, WAccepts pub w → ∀ A, imtRoot H.h2 A = some pub.ASPRoot →
      MemberOrBreak H.h2 A w.label w.aspPath) ∧
    W6_OutputsDetermined WAccepts ∧
    C3_OutputsDetermined CAccepts ∧
    X1_OneSpendIdWW H WAccepts ∧
    X2_OneSpendIdWC H WAccepts CAccepts ∧
    X4_RagequitValue H CAccepts ∧
    X5_WithdrawValue H WAccepts :=
  ⟨fun _ _ ha S hS => stateRoot_leaf h.withdrawSound.w1 ha S hS,
   fun _ _ ha A hA => aspRoot_leaf h.withdrawSound.w2 ha A hA,
   W6_of_W3_W4 h.withdrawSound.w3 h.withdrawSound.w4,
   C3_of_C1_C2 h.commitmentSound.c1 h.commitmentSound.c2,
   X1_of_W3 h.withdrawSound.w3,
   X2_of_W3_C1_C2 h.withdrawSound.w3 h.commitmentSound.c1 h.commitmentSound.c2,
   X4_of_C1 h.commitmentSound.c1,
   X5_of_W4 h.withdrawSound.w4⟩

end Holds

/-! ## The fallback of D3 -/

/-- The contract's check on the two depth signals, `PrivacyPool.sol:53` (K4). -/
def DepthsCapped (pub : WithdrawPublic) : Prop :=
  pub.stateTreeDepth.val ≤ MAX_TREE_DEPTH ∧ pub.ASPTreeDepth.val ≤ MAX_TREE_DEPTH

/-- `WAccepts` restricted to the proofs that pass the contract's depth check. -/
def Capped (WAccepts : WithdrawPublic → WithdrawWitness → Prop) :
    WithdrawPublic → WithdrawWitness → Prop :=
  fun pub w => WAccepts pub w ∧ DepthsCapped pub

/-- The fallback of D3: `Holds` with W1 and W2 claimed only for the proofs that pass the
contract's depth check. Everything else is as in `Holds`. Admissible as the top theorem's
conclusion only under D3 above. -/
structure HoldsCapped (H : Hashes) (WAccepts : WithdrawPublic → WithdrawWitness → Prop)
    (CAccepts : CommitmentPublic → CommitmentWitness → Prop) : Prop where
  /-- W1, for depth signals up to 32. -/
  w1 : W1_NoteInState H (Capped WAccepts)
  /-- W2, for depth signals up to 32. -/
  w2 : W2_LabelApproved H (Capped WAccepts)
  /-- W3, for every depth. -/
  w3 : W3_NullifierOfNote H WAccepts
  /-- W4, for every depth. -/
  w4 : W4_ChangeNote H WAccepts
  /-- W5, for every depth. -/
  w5 : W5_FreshNullifier WAccepts
  /-- W7. -/
  withdrawComplete : WithdrawComplete H WAccepts
  /-- C1 and C2. -/
  commitmentSound : CommitmentSound H CAccepts
  /-- C4. -/
  commitmentComplete : CommitmentComplete H CAccepts

/-- `Holds` implies its fallback: the fallback asks for less, never for more. -/
theorem Holds.capped {H : Hashes} {WAccepts : WithdrawPublic → WithdrawWitness → Prop}
    {CAccepts : CommitmentPublic → CommitmentWitness → Prop} (h : Holds H WAccepts CAccepts) :
    HoldsCapped H WAccepts CAccepts where
  w1 := fun pub w ha => h.withdrawSound.w1 pub w ha.1
  w2 := fun pub w ha => h.withdrawSound.w2 pub w ha.1
  w3 := h.withdrawSound.w3
  w4 := h.withdrawSound.w4
  w5 := h.withdrawSound.w5
  withdrawComplete := h.withdrawComplete
  commitmentSound := h.commitmentSound
  commitmentComplete := h.commitmentComplete

/-- The fallback is the full statement about the proofs the pool acts on: `Holds`, and with it
`Holds.consequences`, for the relation restricted to depth signals up to 32. -/
theorem HoldsCapped.toHolds {H : Hashes} {WAccepts : WithdrawPublic → WithdrawWitness → Prop}
    {CAccepts : CommitmentPublic → CommitmentWitness → Prop}
    (h : HoldsCapped H WAccepts CAccepts) : Holds H (Capped WAccepts) CAccepts where
  withdrawSound :=
    { w1 := h.w1
      w2 := h.w2
      w3 := fun pub w ha => h.w3 pub w ha.1
      w4 := fun pub w ha => h.w4 pub w ha.1
      w5 := fun pub w ha => h.w5 pub w ha.1 }
  withdrawComplete := by
    intro S A R RA v l n s n' s' x ctx dS dA hS hA hc hl zS zA hv hx hn l0 n0 s0 n'0 s'0
      hdS hdA bS bA
    obtain ⟨sp, ap, ha⟩ := h.withdrawComplete S A R RA v l n s n' s' x ctx dS dA hS hA hc hl
      zS zA hv hx hn l0 n0 s0 n'0 s'0 hdS hdA bS bA
    exact ⟨sp, ap, ha,
      show dS.val ≤ MAX_TREE_DEPTH ∧ dA.val ≤ MAX_TREE_DEPTH from ⟨by omega, by omega⟩⟩
  commitmentSound := h.commitmentSound
  commitmentComplete := h.commitmentComplete

/-! ## Sanity: the statement can be met, and not by everything

More of the same kind, one wrong circuit per property: `Mutants.lean`. -/

/-- The relation that accepts exactly what W1 to W5 allow. -/
def IdealW (H : Hashes) (pub : WithdrawPublic) (w : WithdrawWitness) : Prop :=
  climb H.h2 (w.spent H) w.statePath = pub.stateRoot ∧
  climb H.h2 w.label w.aspPath = pub.ASPRoot ∧
  pub.existingNullifierHash = nullifierHash H w.existingNullifier ∧
  (pub.withdrawnValue.val ≤ w.existingValue.val ∧
    pub.newCommitmentHash = w.change H pub.withdrawnValue) ∧
  w.newNullifier ≠ w.existingNullifier

/-- The relation that accepts exactly what C1 and C2 allow. -/
def IdealC (H : Hashes) (pub : CommitmentPublic) (w : CommitmentWitness) : Prop :=
  pub.commitmentHash = commitment H pub.value pub.label w.nullifier w.secret ∧
  pub.nullifierHash = nullifierHash H w.nullifier

/-- The statement is not contradictory: for every hash, the ideal relations satisfy it. So
soundness and completeness do not exclude each other. -/
theorem ideal_holds (H : Hashes) : Holds H (IdealW H) (IdealC H) where
  withdrawSound :=
    { w1 := fun _ _ h => h.1
      w2 := fun _ _ h => h.2.1
      w3 := fun _ _ h => h.2.2.1
      w4 := fun _ _ h => h.2.2.2.1
      w5 := fun _ _ h => h.2.2.2.2 }
  withdrawComplete := by
    intro S A R RA v l n s n' s' x ctx dS dA hS hA hc hl _ _ _ hx hn _ _ _ _ _ _ _ _ _
    obtain ⟨sp, hsp, -⟩ := membershipComplete H.h2 S _ R hS hc
    obtain ⟨ap, hap, -⟩ := membershipComplete H.h2 A _ RA hA hl
    exact ⟨sp, ap, hsp, hap, rfl, ⟨hx, rfl⟩, hn⟩
  commitmentSound := { c1 := fun _ _ h => h.1, c2 := fun _ _ h => h.2 }
  commitmentComplete := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-- The statement is not empty: a relation that accepts everything fails it, for every hash. -/
theorem acceptAll_not_holds (H : Hashes) : ¬ Holds H (fun _ _ => True) (fun _ _ => True) := by
  intro h
  exact h.withdrawSound.w5 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, [], []⟩ trivial rfl

/-- The statement is not empty on the honest side either: a relation that accepts nothing fails
it, for every hash. -/
theorem acceptNone_not_holds (H : Hashes) : ¬ Holds H (fun _ _ => False) (fun _ _ => False) := by
  intro h
  have : Fact (1 < SNARK_SCALAR_FIELD) := ⟨by unfold SNARK_SCALAR_FIELD; norm_num⟩
  have h1 : (1 : F).val < 2 ^ 128 := by rw [ZMod.val_one]; norm_num
  exact h.commitmentComplete 1 1 1 1 h1 one_ne_zero one_ne_zero one_ne_zero

/-- Nor is withdrawal completeness empty: for every hash under which one fixed commitment is
non-zero, a relation that accepts nothing fails W7 (a one-leaf state tree, a one-leaf ASP tree,
amount 0). -/
theorem acceptNone_not_withdrawComplete (H : Hashes) (hc : commitment H 1 1 1 2 ≠ 0) :
    ¬ WithdrawComplete H (fun _ _ => False) := by
  intro h
  have : Fact (1 < SNARK_SCALAR_FIELD) := ⟨by unfold SNARK_SCALAR_FIELD; norm_num⟩
  have h1 : (1 : F).val < 2 ^ 128 := by rw [ZMod.val_one]; norm_num
  have h21 : (2 : F) ≠ 1 := by decide +kernel
  have h20 : (2 : F) ≠ 0 := by decide +kernel
  obtain ⟨_, _, hf⟩ := h [commitment H 1 1 1 2] [1] (commitment H 1 1 1 2) 1 1 1 1 2 2 1 0 0 0 0
    (by simp [imtRoot]) (by simp [imtRoot]) (by simp) (by simp)
    ⟨by simpa using hc.symm, by simp [imtPairs]⟩ ⟨by simp, by simp [imtPairs]⟩
    h1 (by simp) h21 one_ne_zero one_ne_zero h20 h20 one_ne_zero
    (by simp [imtDepth]) (by simp [imtDepth]) (by simp [imtDepth]) (by simp [imtDepth])
  exact hf

end PPStatement
