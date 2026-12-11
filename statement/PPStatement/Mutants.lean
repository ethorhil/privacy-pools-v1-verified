import PPStatement.Statement

/-!
# Wrong circuits the statement refuses

Evidence, inside the statement package, that the properties of `Holds` have teeth. Seven relations
below are the ideal one (`IdealW`, `IdealC` of `Statement.lean`) with one check removed, each
refuted by exactly the property meant to catch it (W1 to W4, C1, C2), for every hash. The eighth,
`NoFull`, is sound and adds a restriction; W7 refutes it. W5 and C4 have their wrong circuits in
`Statement.lean` (`acceptAll_not_holds`, `acceptNone_not_holds`). The last two theorems are about
rule 2: for every path function, a constraint system that leaves a root free fails W1 or W2.
These checks come from a review of the statement, made before the statement
was frozen.

These theorems also guard later changes to the statement: a change that weakens a property
stops that property's theorem here from compiling.

Not refuted, by design: a relation that ignores `context` or the two depth signals
(`ideal_any_context_depth`). See `ASSUMPTIONS.md` S3a, S3b and D1 to D3 in `Statement.lean`.
-/

namespace PPStatement.Mutants

local instance : Fact (1 < SNARK_SCALAR_FIELD) := ⟨by unfold SNARK_SCALAR_FIELD; norm_num⟩

theorem ne_add_one (a : F) : a ≠ a + 1 := by
  intro h
  have h1 : (1 : F) = 0 := by
    have := congrArg (fun t => t - a) h
    simpa using this.symm
  exact one_ne_zero h1

variable (H : Hashes)

/-- A fixed witness: all zero except the new nullifier. -/
def w0 : WithdrawWitness := ⟨0, 0, 0, 0, 1, 0, [], []⟩

/-! ### Soundness mutants: `IdealW` with one conjunct dropped -/

/-- No state-tree check. -/
def NoState (pub : WithdrawPublic) (w : WithdrawWitness) : Prop :=
  climb H.h2 w.label w.aspPath = pub.ASPRoot ∧
  pub.existingNullifierHash = nullifierHash H w.existingNullifier ∧
  (pub.withdrawnValue.val ≤ w.existingValue.val ∧
    pub.newCommitmentHash = w.change H pub.withdrawnValue) ∧
  w.newNullifier ≠ w.existingNullifier

theorem noState_fails_W1 : ¬ W1_NoteInState H (NoState H) := by
  intro h
  have := h ⟨w0.change H 0, nullifierHash H 0, 0, w0.spent H + 1, 0, 0, 0, 0⟩ w0
    ⟨rfl, rfl, ⟨le_refl _, rfl⟩, one_ne_zero⟩
  exact ne_add_one _ this

/-- No ASP check. -/
def NoASP (pub : WithdrawPublic) (w : WithdrawWitness) : Prop :=
  climb H.h2 (w.spent H) w.statePath = pub.stateRoot ∧
  pub.existingNullifierHash = nullifierHash H w.existingNullifier ∧
  (pub.withdrawnValue.val ≤ w.existingValue.val ∧
    pub.newCommitmentHash = w.change H pub.withdrawnValue) ∧
  w.newNullifier ≠ w.existingNullifier

theorem noASP_fails_W2 : ¬ W2_LabelApproved H (NoASP H) := by
  intro h
  have := h ⟨w0.change H 0, nullifierHash H 0, 0, w0.spent H, 0, (0 : F) + 1, 0, 0⟩ w0
    ⟨rfl, rfl, ⟨le_refl _, rfl⟩, one_ne_zero⟩
  exact ne_add_one _ this

/-- Free nullifier hash. -/
def FreeNullifier (pub : WithdrawPublic) (w : WithdrawWitness) : Prop :=
  climb H.h2 (w.spent H) w.statePath = pub.stateRoot ∧
  climb H.h2 w.label w.aspPath = pub.ASPRoot ∧
  (pub.withdrawnValue.val ≤ w.existingValue.val ∧
    pub.newCommitmentHash = w.change H pub.withdrawnValue) ∧
  w.newNullifier ≠ w.existingNullifier

theorem freeNullifier_fails_W3 : ¬ W3_NullifierOfNote H (FreeNullifier H) := by
  intro h
  have := h ⟨w0.change H 0, nullifierHash H 0 + 1, 0, w0.spent H, 0, 0, 0, 0⟩ w0
    ⟨rfl, rfl, ⟨le_refl _, rfl⟩, one_ne_zero⟩
  exact ne_add_one _ this.symm

/-- No comparison of the amount with the note's value (field subtraction only). -/
def NoRange (pub : WithdrawPublic) (w : WithdrawWitness) : Prop :=
  climb H.h2 (w.spent H) w.statePath = pub.stateRoot ∧
  climb H.h2 w.label w.aspPath = pub.ASPRoot ∧
  pub.existingNullifierHash = nullifierHash H w.existingNullifier ∧
  pub.newCommitmentHash = w.change H pub.withdrawnValue ∧
  w.newNullifier ≠ w.existingNullifier

theorem noRange_fails_W4 : ¬ W4_ChangeNote H (NoRange H) := by
  intro h
  have := (h ⟨w0.change H 1, nullifierHash H 0, 1, w0.spent H, 0, 0, 0, 0⟩ w0
    ⟨rfl, rfl, rfl, rfl, one_ne_zero⟩).1
  have h1 : (1 : F).val = 1 := ZMod.val_one _
  have h0 : (w0.existingValue).val = 0 := by simp [w0]
  simp only [h1, h0] at this
  omega

/-- Free change commitment. -/
def FreeChange (pub : WithdrawPublic) (w : WithdrawWitness) : Prop :=
  climb H.h2 (w.spent H) w.statePath = pub.stateRoot ∧
  climb H.h2 w.label w.aspPath = pub.ASPRoot ∧
  pub.existingNullifierHash = nullifierHash H w.existingNullifier ∧
  pub.withdrawnValue.val ≤ w.existingValue.val ∧
  w.newNullifier ≠ w.existingNullifier

theorem freeChange_fails_W4 : ¬ W4_ChangeNote H (FreeChange H) := by
  intro h
  have := (h ⟨w0.change H 0 + 1, nullifierHash H 0, 0, w0.spent H, 0, 0, 0, 0⟩ w0
    ⟨rfl, rfl, rfl, le_refl _, one_ne_zero⟩).2
  exact ne_add_one _ this.symm

/-- Commitment circuit: free commitment. -/
theorem freeCommit_fails_C1 :
    ¬ C1_Opens H (fun pub w => pub.nullifierHash = nullifierHash H w.nullifier) := by
  intro h
  have := h ⟨commitment H 0 0 0 0 + 1, nullifierHash H 0, 0, 0⟩ ⟨0, 0⟩ rfl
  exact ne_add_one _ this.symm

/-- Commitment circuit: free nullifier hash. -/
theorem freeNh_fails_C2 :
    ¬ C2_NullifierOfNote H
      (fun pub w => pub.commitmentHash = commitment H pub.value pub.label w.nullifier w.secret) := by
  intro h
  have := h ⟨commitment H 0 0 0 0, nullifierHash H 0 + 1, 0, 0⟩ ⟨0, 0⟩ rfl
  exact ne_add_one _ this.symm

/-! ### What the statement does not see (by design): context and depths are free -/

theorem ideal_any_context_depth (pub : WithdrawPublic) (w : WithdrawWitness) (c d d' : F)
    (h : IdealW H pub w) :
    IdealW H { pub with context := c, stateTreeDepth := d, ASPTreeDepth := d' } w := h

/-! ### Completeness mutant: a circuit that rejects a full withdrawal (change value 0) -/

/-- Ideal, but refuses to leave a zero-value change note. Sound, and refuted by W7. -/
def NoFull (pub : WithdrawPublic) (w : WithdrawWitness) : Prop :=
  IdealW H pub w ∧ pub.withdrawnValue ≠ w.existingValue

theorem noFull_sound : WithdrawSound H (NoFull H) where
  w1 := fun _ _ h => h.1.1
  w2 := fun _ _ h => h.1.2.1
  w3 := fun _ _ h => h.1.2.2.1
  w4 := fun _ _ h => h.1.2.2.2.1
  w5 := fun _ _ h => h.1.2.2.2.2

theorem noFull_fails_W7 (hc : commitment H 1 1 1 2 ≠ 0) : ¬ WithdrawComplete H (NoFull H) := by
  intro h
  have h1 : (1 : F).val < 2 ^ 128 := by rw [ZMod.val_one]; norm_num
  have h21 : (2 : F) ≠ 1 := by decide +kernel
  have h20 : (2 : F) ≠ 0 := by decide +kernel
  obtain ⟨_, _, hf⟩ := h [commitment H 1 1 1 2] [1] (commitment H 1 1 1 2) 1 1 1 1 2 2 1 1 0 0 0
    (by simp [imtRoot]) (by simp [imtRoot]) (by simp) (by simp)
    ⟨by simpa using hc.symm, by simp [imtPairs]⟩ ⟨by simp, by simp [imtPairs]⟩
    h1 (le_refl _) h21 one_ne_zero one_ne_zero h20 h20 one_ne_zero
    (by simp [imtDepth]) (by simp [imtDepth]) (by simp [imtDepth]) (by simp [imtDepth])
  exact hf.2 rfl

/-! ### Rule 2 (`WAcceptsOf`) has teeth for every path function -/

/-- Rule 2 has teeth for every path function: a constraint system that accepts the same inputs
under two different state roots fails W1, whatever `pathOf` is. -/
theorem freeRoot_fails_W1 (Sat : WithdrawPublic → WithdrawInputs → Prop)
    (pathOf : MerkleInput → List (Step F)) (pub : WithdrawPublic) (i : WithdrawInputs) (R' : F)
    (hR : R' ≠ pub.stateRoot) (h0 : Sat pub i) (h1 : Sat { pub with stateRoot := R' } i) :
    ¬ W1_NoteInState H (WAcceptsOf Sat pathOf) := by
  intro h
  have e0 := h pub (i.toWitness pathOf pub) ⟨i, h0, rfl⟩
  have e1 := h { pub with stateRoot := R' } (i.toWitness pathOf { pub with stateRoot := R' })
    ⟨i, h1, rfl⟩
  exact hR (e1.symm.trans e0)

/-- The same for the ASP root and W2. -/
theorem freeASPRoot_fails_W2 (Sat : WithdrawPublic → WithdrawInputs → Prop)
    (pathOf : MerkleInput → List (Step F)) (pub : WithdrawPublic) (i : WithdrawInputs) (R' : F)
    (hR : R' ≠ pub.ASPRoot) (h0 : Sat pub i) (h1 : Sat { pub with ASPRoot := R' } i) :
    ¬ W2_LabelApproved H (WAcceptsOf Sat pathOf) := by
  intro h
  have e0 := h pub (i.toWitness pathOf pub) ⟨i, h0, rfl⟩
  have e1 := h { pub with ASPRoot := R' } (i.toWitness pathOf { pub with ASPRoot := R' })
    ⟨i, h1, rfl⟩
  exact hR (e1.symm.trans e0)

end PPStatement.Mutants
