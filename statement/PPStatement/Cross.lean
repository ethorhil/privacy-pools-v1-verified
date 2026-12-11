import PPStatement.Withdraw
import PPStatement.Commitment

/-!
# Across proofs: one spend identifier and one value per note

Consequences of W3, W4, C1 and C2, proved here for every hash and every pair of relations. Each
"unless" names the colliding values from the witnesses; none is "some collision
exists".

Conservation (over any sequence of deposits, withdrawals and ragequits the pool pays out no more
than was deposited under a label) is not stated in this file and is not part of `Holds`. It is
stated and proved separately: `Conservation.lean`, `ConservationProof.lean`.
-/

namespace PPStatement

variable (H : Hashes)

/-- Two different openings `(v, l, n, s)` and `(v', l', n', s')` of one commitment: they collide in
`h3`, or their precommitments collide in `h2`. Named from the witnesses. -/
def OpeningsCollide (v l n s v' l' n' s' : F) : Prop :=
  ((v, l, H.h2 n s) ≠ (v', l', H.h2 n' s') ∧ H.h3 v l (H.h2 n s) = H.h3 v' l' (H.h2 n' s')) ∨
  ((n, s) ≠ (n', s') ∧ H.h2 n s = H.h2 n' s')

/-- Two different inputs of `h3` with the same output. -/
def LeafCollides (v l pre v' l' pre' : F) : Prop :=
  (v, l, pre) ≠ (v', l', pre') ∧ H.h3 v l pre = H.h3 v' l' pre'

/-- One commitment has one opening, unless two openings collide. -/
theorem opening_unique (v l n s v' l' n' s' : F)
    (h : commitment H v l n s = commitment H v' l' n' s') :
    (v = v' ∧ l = l' ∧ n = n' ∧ s = s') ∨ OpeningsCollide H v l n s v' l' n' s' := by
  by_cases h3 : (v, l, H.h2 n s) = (v', l', H.h2 n' s')
  · by_cases h2 : (n, s) = (n', s')
    · left
      simp only [Prod.mk.injEq] at h2 h3
      exact ⟨h3.1, h3.2.1, h2.1, h2.2⟩
    · right; right
      simp only [Prod.mk.injEq] at h3
      exact ⟨h2, h3.2.2⟩
  · right; left
    exact ⟨h3, h⟩

/-- The key fact behind X1 and X2. -/
theorem nullifier_of_same_commitment (v l n s v' l' n' s' : F)
    (h : commitment H v l n s = commitment H v' l' n' s') :
    nullifierHash H n = nullifierHash H n' ∨ OpeningsCollide H v l n s v' l' n' s' := by
  rcases opening_unique H v l n s v' l' n' s' h with ⟨_, _, hn, _⟩ | hc
  · exact Or.inl (by rw [hn])
  · exact Or.inr hc

section

variable (WAccepts : WithdrawPublic → WithdrawWitness → Prop)
  (CAccepts : CommitmentPublic → CommitmentWitness → Prop)

/-- X1. Two accepted withdrawals that spend the same note publish the same nullifier hash, unless
their two openings of the note collide. With the contract's spent-set (`State.sol:123-129`) this
rules out spending one note twice. -/
def X1_OneSpendIdWW : Prop :=
  ∀ pub w pub' w', WAccepts pub w → WAccepts pub' w' → w.spent H = w'.spent H →
    pub.existingNullifierHash = pub'.existingNullifierHash ∨
    OpeningsCollide H w.existingValue w.label w.existingNullifier w.existingSecret
      w'.existingValue w'.label w'.existingNullifier w'.existingSecret

/-- X2. A withdrawal and a ragequit of the same note publish the same nullifier hash, unless the
two openings collide. Rules out ragequitting a note and also withdrawing it. -/
def X2_OneSpendIdWC : Prop :=
  ∀ wpub w cpub cw, WAccepts wpub w → CAccepts cpub cw → w.spent H = cpub.commitmentHash →
    wpub.existingNullifierHash = cpub.nullifierHash ∨
    OpeningsCollide H w.existingValue w.label w.existingNullifier w.existingSecret
      cpub.value cpub.label cw.nullifier cw.secret

/-- X4. A ragequit of a leaf that the pool computed as `h3 v l pre` (every deposit leaf is,
`PrivacyPool.sol:98`) publishes the value `v` and the label `l`, unless the prover's opening and
the pool's inputs are a named `h3` collision. Rules out a ragequit that is paid more than the
deposit, or by a caller who is not the label's depositor. -/
def X4_RagequitValue : Prop :=
  ∀ pub w v l pre, CAccepts pub w → pub.commitmentHash = H.h3 v l pre →
    (pub.value = v ∧ pub.label = l) ∨
    LeafCollides H pub.value pub.label (precommitment H w.nullifier w.secret) v l pre

/-- X5. A withdrawal that spends a leaf the pool computed as `h3 v l pre` pays out at most `v` and
carries the label `l` into the change note, unless the prover's opening and the pool's inputs are
a named `h3` collision. Rules out withdrawing more than the note's value. -/
def X5_WithdrawValue : Prop :=
  ∀ pub w v l pre, WAccepts pub w → w.spent H = H.h3 v l pre →
    (pub.withdrawnValue.val ≤ v.val ∧
      pub.newCommitmentHash = commitment H (v - pub.withdrawnValue) l w.newNullifier w.newSecret) ∨
    LeafCollides H w.existingValue w.label
      (precommitment H w.existingNullifier w.existingSecret) v l pre

end

variable {H} {WAccepts : WithdrawPublic → WithdrawWitness → Prop}
  {CAccepts : CommitmentPublic → CommitmentWitness → Prop}

theorem X1_of_W3 (h3 : W3_NullifierOfNote H WAccepts) : X1_OneSpendIdWW H WAccepts := by
  intro pub w pub' w' ha ha' hc
  rw [h3 pub w ha, h3 pub' w' ha']
  exact nullifier_of_same_commitment H _ _ _ _ _ _ _ _ hc

theorem X2_of_W3_C1_C2 (h3 : W3_NullifierOfNote H WAccepts) (c1 : C1_Opens H CAccepts)
    (c2 : C2_NullifierOfNote H CAccepts) : X2_OneSpendIdWC H WAccepts CAccepts := by
  intro wpub w cpub cw hw hc hs
  rw [h3 wpub w hw, c2 cpub cw hc]
  rw [c1 cpub cw hc] at hs
  exact nullifier_of_same_commitment H _ _ _ _ _ _ _ _ hs

theorem X4_of_C1 (c1 : C1_Opens H CAccepts) : X4_RagequitValue H CAccepts := by
  intro pub w v l pre ha hleaf
  rw [c1 pub w ha] at hleaf
  by_cases h : (pub.value, pub.label, precommitment H w.nullifier w.secret) = (v, l, pre)
  · simp only [Prod.mk.injEq] at h
    exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr ⟨h, hleaf⟩

theorem X5_of_W4 (h4 : W4_ChangeNote H WAccepts) : X5_WithdrawValue H WAccepts := by
  intro pub w v l pre ha hleaf
  by_cases h : (w.existingValue, w.label,
      precommitment H w.existingNullifier w.existingSecret) = (v, l, pre)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨hle, hnew⟩ := h4 pub w ha
    left
    rw [← h.1, ← h.2.1]
    exact ⟨hle, hnew⟩
  · exact Or.inr ⟨h, hleaf⟩

end PPStatement
