import PPStatement.Statement
import PPStatement.Contract

/-!
# Worked example for conservation: deposit, partial withdrawal, ASP removal, ragequit

The Privacy Pools project's own scenario
`contracts/test/integration/IntegrationNative.t.sol:298-343` (`test_aspRemoval`), as one trace of
the pool model of `Contract.lean`, with the numbers as theorems. Amounts are in whole units
(the test uses ether; the model does not care).

1. Alice deposits 100 under the fresh label `ℓ = labelOf 1`; the leaf is `c1`.
2. A withdrawal of 40 from `c1`: the pool pays 40 (the relay split outside the pool is K10, not
   modelled) and inserts the change note `c2` of value 60 with the same label.
3. The ASP posts a root without `ℓ`. A withdrawal from the change note is refused: with the old
   root by the contract's root check, with the new root unless the proof's ASP path exhibits a
   named hash event (`MemberOrBreak` with `ℓ` not a leaf).
4. Alice ragequits `c2`: the pool pays 60.
5. Neither `c1` nor `c2` can pay again, unless an accepted witness opens one of them differently
   (`OpeningsCollide`, a named collision between values of the trace).

Acceptance predicates: `IdealW` and `IdealC` (`Statement.lean`). The hash stays abstract. The
example needs exactly these facts about it, all hypotheses by name, all about values of this
trace: `c1 ≠ 0`, `c2 ≠ 0`, `c2 ≠ c1` (the pool refuses a zero or repeated leaf) and
`h1 n2 ≠ h1 n1` (else the ragequit of `c2` would hit a spent nullifier hash). Plus `n2 ≠ n1` (W5),
which is a choice of the user, not a fact about the hash.
-/

namespace PPStatement.ConservationExample

open PPStatement

variable (H : Hashes) (labelOf : ℕ → F) (n1 s1 n2 s2 : F)

/-- Alice. The address type is `Bool`; any type with one named element would do. -/
abbrev alice : Bool := true

/-- The deposit's label: the pool's first nonce, `PrivacyPool.sol:93`. -/
def ℓ : F := labelOf 1

/-- The deposit leaf: value 100, label `ℓ`, precommitment `h2 n1 s1`. -/
def c1 : F := commitment H 100 (ℓ labelOf) n1 s1

/-- The change note: value 60, label `ℓ`, the new nullifier and secret. -/
def c2 : F := commitment H 60 (ℓ labelOf) n2 s2

/-! ## The states of the trace -/

/-- After the deposit. -/
def st1 : PoolState Bool :=
  { nonce := 1, dead := false,
    roots := Function.update (fun _ => 0) 1 (IMT.push H IMT.empty (c1 H labelOf n1 s1)).root,
    currentRootIndex := 1,
    tree := IMT.push H IMT.empty (c1 H labelOf n1 s1),
    spent := ∅,
    depositors := Function.update (fun _ => none) (ℓ labelOf) (some alice) }

/-- The withdrawal's eight public signals: change note, spent nullifier hash, 40, the state root
after the deposit (`c1`, a one-leaf tree), depth 0, the ASP root of the one-label list `[ℓ]`
(that is `ℓ`), depth 0, and some context. -/
def pubW (ctx : F) : Fin 8 → F :=
  ![c2 H labelOf n2 s2, nullifierHash H n1, 40, c1 H labelOf n1 s1, 0, ℓ labelOf, 0, ctx]

/-- After the withdrawal. -/
def st2 : PoolState Bool :=
  let s := st1 H labelOf n1 s1
  let t := IMT.push H s.tree (c2 H labelOf n2 s2)
  { s with spent := insert (nullifierHash H n1) s.spent, tree := t,
           roots := Function.update s.roots 2 t.root, currentRootIndex := 2 }

/-- The ragequit's four public signals: `c2`, its nullifier hash, 60, `ℓ`. -/
def pubR : Fin 4 → F := ![c2 H labelOf n2 s2, nullifierHash H n2, 60, ℓ labelOf]

/-- After the ragequit. -/
def st3 : PoolState Bool :=
  let s := st2 H labelOf n1 s1 n2 s2
  { s with spent := insert (nullifierHash H n2) s.spent }

/-! ## Small arithmetic -/

theorem val_small (k : ℕ) (hk : k < SNARK_SCALAR_FIELD) : ((k : ℕ) : F).val = k :=
  ZMod.val_natCast_of_lt hk

theorem val_40 : (40 : F).val = 40 := by
  have := val_small 40 (by unfold SNARK_SCALAR_FIELD; norm_num)
  simpa using this

theorem val_60 : (60 : F).val = 60 := by
  have := val_small 60 (by unfold SNARK_SCALAR_FIELD; norm_num)
  simpa using this

theorem val_100 : (100 : F).val = 100 := by
  have := val_small 100 (by unfold SNARK_SCALAR_FIELD; norm_num)
  simpa using this

/-! ## Helpers for the proofs below -/

theorem push_empty (c : F) :
    IMT.push H IMT.empty c = ⟨1, 0, Function.update (fun _ => 0) 0 c, [c]⟩ := by
  simp [IMT.push, IMT.empty, insertClimb]

theorem empty_leaves : IMT.empty.leaves = [] := rfl

/-! ## Step 1: the deposit -/

theorem step1 (hc1 : c1 H labelOf n1 s1 ≠ 0) :
    PoolState.deposit H labelOf PoolState.initial alice 100 (H.h2 n1 s1).val =
      some (st1 H labelOf n1 s1, c1 H labelOf n1 s1) := by
  have hc1' : H.h3 100 (labelOf 1) (H.h2 n1 s1) ≠ 0 := hc1
  simp [PoolState.deposit, PoolState.initial, PoolState.insertLeaf, IMT.insert, empty_leaves,
    hc1', st1, c1, commitment, precommitment, ℓ, push_empty, IMT.root, MAX_TREE_DEPTH,
    ROOT_HISTORY_SIZE]

/-! ## Step 2: withdraw 40 from `c1` -/

/-- The honest witness of the withdrawal: the note `(100, ℓ, n1, s1)`, the new secrets, and empty
paths (both trees have one leaf, so the root is the leaf). -/
def witW : WithdrawWitness := ⟨100, ℓ labelOf, n1, s1, n2, s2, [], []⟩

theorem witW_accepted (ctx : F) (hn : n2 ≠ n1) :
    IdealW H (WithdrawPublic.ofSignals (pubW H labelOf n1 s1 n2 s2 ctx))
      (witW labelOf n1 s1 n2 s2) := by
  refine ⟨rfl, rfl, rfl, ⟨?_, ?_⟩, hn⟩
  · show (40 : F).val ≤ (100 : F).val
    rw [val_40, val_100]; norm_num
  · show commitment H 60 (ℓ labelOf) n2 s2 = commitment H ((100 : F) - 40) (ℓ labelOf) n2 s2
    rw [show (100 : F) - 40 = 60 by norm_num]

theorem step2 (ctx : F) (hc1 : c1 H labelOf n1 s1 ≠ 0) (hc2 : c2 H labelOf n2 s2 ≠ 0)
    (hc12 : c2 H labelOf n2 s2 ≠ c1 H labelOf n1 s1) (hn : n2 ≠ n1) :
    PoolState.withdraw H (st1 H labelOf n1 s1) (pubW H labelOf n1 s1 n2 s2 ctx) True True
      (ℓ labelOf) (∃ w, IdealW H (WithdrawPublic.ofSignals (pubW H labelOf n1 s1 n2 s2 ctx)) w) =
      some (st2 H labelOf n1 s1 n2 s2, 40) := by
  have hacc : ∃ w, IdealW H (WithdrawPublic.ofSignals (pubW H labelOf n1 s1 n2 s2 ctx)) w :=
    ⟨_, witW_accepted H labelOf n1 s1 n2 s2 ctx hn⟩
  have hroot : (st1 H labelOf n1 s1).isKnownRoot (pubW H labelOf n1 s1 n2 s2 ctx 3) := by
    refine ⟨hc1, 1, by decide, ?_⟩
    simp [st1, push_empty, IMT.root, pubW]
  have hdep : ¬ (MAX_TREE_DEPTH < (pubW H labelOf n1 s1 n2 s2 ctx 4).val ∨
      MAX_TREE_DEPTH < (pubW H labelOf n1 s1 n2 s2 ctx 6).val) := by
    simp [pubW, MAX_TREE_DEPTH]
  have h5 : pubW H labelOf n1 s1 n2 s2 ctx 5 = ℓ labelOf := rfl
  have hnotin : pubW H labelOf n1 s1 n2 s2 ctx 1 ∉ (st1 H labelOf n1 s1).spent := by
    simp [st1]
  have hsp : (st1 H labelOf n1 s1).spend (pubW H labelOf n1 s1 n2 s2 ctx 1) =
      some { st1 H labelOf n1 s1 with
        spent := insert (nullifierHash H n1) (st1 H labelOf n1 s1).spent } := by
    unfold PoolState.spend; rw [ite_eq_right_of_eq_false _ _ (eq_false hnotin)]; rfl
  have hti : (st1 H labelOf n1 s1).tree.insert H (c2 H labelOf n2 s2) =
      some (IMT.push H (st1 H labelOf n1 s1).tree (c2 H labelOf n2 s2)) := by
    unfold IMT.insert
    rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    show ¬ (c2 H labelOf n2 s2 = 0 ∨
      c2 H labelOf n2 s2 ∈ (IMT.push H IMT.empty (c1 H labelOf n1 s1)).leaves)
    rw [push_empty]
    simp [hc2, hc12]
  have hdepth : (IMT.push H (st1 H labelOf n1 s1).tree (c2 H labelOf n2 s2)).depth = 1 := rfl
  have hins : ({ st1 H labelOf n1 s1 with
        spent := insert (nullifierHash H n1) (st1 H labelOf n1 s1).spent } :
        PoolState Bool).insertLeaf H (pubW H labelOf n1 s1 n2 s2 ctx 0) =
      some (st2 H labelOf n1 s1 n2 s2) := by
    unfold PoolState.insertLeaf
    dsimp only
    rw [show pubW H labelOf n1 s1 n2 s2 ctx 0 = c2 H labelOf n2 s2 from rfl, hti]
    dsimp only
    rw [hdepth, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (MAX_TREE_DEPTH < 1) by decide))]
    rfl
  unfold PoolState.withdraw
  simp only [hacc, hroot, hdep, h5, ne_eq, not_true_eq_false, ↓reduceIte,
    hsp, hins, Option.map_some]
  rw [show pubW H labelOf n1 s1 n2 s2 ctx 2 = 40 from rfl, val_40]

/-! ## Step 3: the ASP removes `ℓ`; no further withdrawal from the change note -/

theorem withdraw_some_asp {s : PoolState Bool} {pub : Fin 8 → F} {sp co : Prop} {asp : F}
    {v : Prop} {r : PoolState Bool × ℕ} (h : PoolState.withdraw H s pub sp co asp v = some r) :
    pub 5 = asp ∧ v ∧ pub 1 ∉ s.spent := by
  unfold PoolState.withdraw at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  refine ⟨by simpa using h5, by simpa using h6, fun hmem => ?_⟩
  simp [PoolState.spend, hmem] at h

/-- 3a. With the old ASP root (the proof the user still holds), the contract's root check refuses,
for every proof. -/
theorem step3_oldRoot (pub : Fin 8 → F) (sp co v : Prop) (RA' : F) (hpub : pub 5 = ℓ labelOf)
    (hR : ℓ labelOf ≠ RA') :
    PoolState.withdraw H (st2 H labelOf n1 s1 n2 s2) pub sp co RA' v = none := by
  exact Option.eq_none_iff_forall_ne_some.mpr fun r hr =>
    hR (hpub ▸ (withdraw_some_asp H hr).1)

/-- 3b. With the new ASP root of a label list `A'` without `ℓ`, a withdrawal whose accepted witness
spends a note of label `ℓ` goes through only if its ASP path exhibits one of the three named hash
events of `MemberOrBreak` against `A'`. -/
theorem step3_newRoot (A' : List F) (RA' : F) (hA' : imtRoot H.h2 A' = some RA')
    (hℓ : ℓ labelOf ∉ A') (pub : Fin 8 → F) (w : WithdrawWitness) (sp co : Prop)
    (hw : IdealW H (WithdrawPublic.ofSignals pub) w) (hlabel : w.label = ℓ labelOf)
    (hsome : (PoolState.withdraw H (st2 H labelOf n1 s1 n2 s2) pub sp co RA'
      (∃ w, IdealW H (WithdrawPublic.ofSignals pub) w)).isSome) :
    (∃ q ∈ imtPairs H.h2 A', H.h2 q.1 q.2 = w.label) ∨
    (∃ p ∈ pathPairs H.h2 w.label w.aspPath, H.h2 p.1 p.2 ∈ A') ∨
    (∃ p ∈ pathPairs H.h2 w.label w.aspPath, ∃ q ∈ imtPairs H.h2 A',
      p ≠ q ∧ H.h2 p.1 p.2 = H.h2 q.1 q.2) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  have h5 := (withdraw_some_asp H hr).1
  have hc : climb H.h2 w.label w.aspPath = RA' := by rw [hw.2.1]; exact h5
  rcases membershipSound H.h2 A' w.label RA' w.aspPath hA' hc with hm | hm | hm | hm
  · exact absurd (by rw [← hlabel]; exact hm) hℓ
  · exact Or.inl hm
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr hm)

/-! ## Step 4: Alice ragequits the change note -/

def witR : CommitmentWitness := ⟨n2, s2⟩

theorem step4 (hnh : nullifierHash H n2 ≠ nullifierHash H n1) :
    PoolState.ragequit (st2 H labelOf n1 s1 n2 s2) (pubR H labelOf n2 s2) alice
      (∃ w, IdealC H (CommitmentPublic.ofSignals (pubR H labelOf n2 s2)) w) =
      some (st3 H labelOf n1 s1 n2 s2, 60) := by
  have hacc : ∃ w, IdealC H (CommitmentPublic.ofSignals (pubR H labelOf n2 s2)) w :=
    ⟨witR n2 s2, rfl, rfl⟩
  have hdep : (st2 H labelOf n1 s1 n2 s2).depositors (pubR H labelOf n2 s2 3) = some alice := by
    simp [st2, st1, pubR]
  have hmem : pubR H labelOf n2 s2 0 ∈ (st2 H labelOf n1 s1 n2 s2).tree.leaves := by
    show c2 H labelOf n2 s2 ∈ (IMT.push H (st1 H labelOf n1 s1).tree (c2 H labelOf n2 s2)).leaves
    simp [IMT.push]
  have hnotin : pubR H labelOf n2 s2 1 ∉ (st2 H labelOf n1 s1 n2 s2).spent := by
    show nullifierHash H n2 ∉ insert (nullifierHash H n1) (st1 H labelOf n1 s1).spent
    simp [st1, hnh]
  have hsp : (st2 H labelOf n1 s1 n2 s2).spend (pubR H labelOf n2 s2 1) =
      some (st3 H labelOf n1 s1 n2 s2) := by
    unfold PoolState.spend; rw [ite_eq_right_of_eq_false _ _ (eq_false hnotin)]; rfl
  unfold PoolState.ragequit
  simp only [hdep, hacc, hmem, ne_eq, not_true_eq_false, ↓reduceIte, hsp,
    Option.map_some]
  rw [show pubR H labelOf n2 s2 2 = 60 from rfl, val_60]

/-! ## Step 5: neither note pays again -/

theorem ragequit_some_unspent {s : PoolState Bool} {pub : Fin 4 → F} {a : Bool} {v : Prop}
    {r : PoolState Bool × ℕ} (h : PoolState.ragequit s pub a v = some r) :
    v ∧ pub 1 ∉ s.spent := by
  unfold PoolState.ragequit at h
  split_ifs at h with h1 h2 h3
  refine ⟨by simpa using h2, fun hmem => ?_⟩
  simp [PoolState.spend, hmem] at h

/-- 5a. After the trace, a withdrawal whose accepted witness spends `c1` or `c2` is refused, unless
that witness opens the note differently from the trace's opening (a named collision). -/
theorem step5_withdraw (pub : Fin 8 → F) (w : WithdrawWitness) (sp co : Prop) (asp : F)
    (hw : IdealW H (WithdrawPublic.ofSignals pub) w) :
    (w.spent H = c1 H labelOf n1 s1 →
      PoolState.withdraw H (st3 H labelOf n1 s1 n2 s2) pub sp co asp
        (∃ w, IdealW H (WithdrawPublic.ofSignals pub) w) = none ∨
      OpeningsCollide H w.existingValue w.label w.existingNullifier w.existingSecret
        100 (ℓ labelOf) n1 s1) ∧
    (w.spent H = c2 H labelOf n2 s2 →
      PoolState.withdraw H (st3 H labelOf n1 s1 n2 s2) pub sp co asp
        (∃ w, IdealW H (WithdrawPublic.ofSignals pub) w) = none ∨
      OpeningsCollide H w.existingValue w.label w.existingNullifier w.existingSecret
        60 (ℓ labelOf) n2 s2) := by
  have hnh : pub 1 = nullifierHash H w.existingNullifier := hw.2.2.1
  have key : ∀ v l n s, w.spent H = commitment H v l n s →
      nullifierHash H n ∈ (st3 H labelOf n1 s1 n2 s2).spent →
      PoolState.withdraw H (st3 H labelOf n1 s1 n2 s2) pub sp co asp
        (∃ w, IdealW H (WithdrawPublic.ofSignals pub) w) = none ∨
      OpeningsCollide H w.existingValue w.label w.existingNullifier w.existingSecret v l n s := by
    intro v l n s hc hin
    rcases nullifier_of_same_commitment H w.existingValue w.label w.existingNullifier
      w.existingSecret v l n s hc with he | hcol
    · left
      exact Option.eq_none_iff_forall_ne_some.mpr fun r hr =>
        (withdraw_some_asp H hr).2.2 (by rw [hnh, he]; exact hin)
    · exact Or.inr hcol
  refine ⟨fun h => key 100 (ℓ labelOf) n1 s1 h ?_, fun h => key 60 (ℓ labelOf) n2 s2 h ?_⟩ <;>
    simp [st3, st2]

/-- 5b. The same for a ragequit. -/
theorem step5_ragequit (pub : Fin 4 → F) (w : CommitmentWitness) (a : Bool)
    (hw : IdealC H (CommitmentPublic.ofSignals pub) w) :
    (pub 0 = c1 H labelOf n1 s1 →
      PoolState.ragequit (st3 H labelOf n1 s1 n2 s2) pub a
        (∃ w, IdealC H (CommitmentPublic.ofSignals pub) w) = none ∨
      OpeningsCollide H (pub 2) (pub 3) w.nullifier w.secret 100 (ℓ labelOf) n1 s1) ∧
    (pub 0 = c2 H labelOf n2 s2 →
      PoolState.ragequit (st3 H labelOf n1 s1 n2 s2) pub a
        (∃ w, IdealC H (CommitmentPublic.ofSignals pub) w) = none ∨
      OpeningsCollide H (pub 2) (pub 3) w.nullifier w.secret 60 (ℓ labelOf) n2 s2) := by
  have h0 : pub 0 = commitment H (pub 2) (pub 3) w.nullifier w.secret := hw.1
  have h1 : pub 1 = nullifierHash H w.nullifier := hw.2
  have key : ∀ v l n s, pub 0 = commitment H v l n s →
      nullifierHash H n ∈ (st3 H labelOf n1 s1 n2 s2).spent →
      PoolState.ragequit (st3 H labelOf n1 s1 n2 s2) pub a
        (∃ w, IdealC H (CommitmentPublic.ofSignals pub) w) = none ∨
      OpeningsCollide H (pub 2) (pub 3) w.nullifier w.secret v l n s := by
    intro v l n s hc hin
    rcases nullifier_of_same_commitment H (pub 2) (pub 3) w.nullifier w.secret v l n s
      (h0.symm.trans hc) with he | hcol
    · left
      exact Option.eq_none_iff_forall_ne_some.mpr fun r hr =>
        (ragequit_some_unspent hr).2 (by rw [h1, he]; exact hin)
    · exact Or.inr hcol
  refine ⟨fun h => key 100 (ℓ labelOf) n1 s1 h ?_, fun h => key 60 (ℓ labelOf) n2 s2 h ?_⟩ <;>
    simp [st3, st2]

/-! ## The numbers -/

/-- Paid in 100; paid out 40 + 60 = 100: the deposit pays out exactly its value, no more. -/
theorem totals (ctx : F) (hc1 : c1 H labelOf n1 s1 ≠ 0) (hc2 : c2 H labelOf n2 s2 ≠ 0)
    (hc12 : c2 H labelOf n2 s2 ≠ c1 H labelOf n1 s1) (hn : n2 ≠ n1)
    (hnh : nullifierHash H n2 ≠ nullifierHash H n1) :
    ∃ s1' s2' s3' c out1 out2,
      PoolState.deposit H labelOf PoolState.initial alice 100 (H.h2 n1 s1).val = some (s1', c) ∧
      PoolState.withdraw H s1' (pubW H labelOf n1 s1 n2 s2 ctx) True True (ℓ labelOf)
        (∃ w, IdealW H (WithdrawPublic.ofSignals (pubW H labelOf n1 s1 n2 s2 ctx)) w) =
        some (s2', out1) ∧
      PoolState.ragequit s2' (pubR H labelOf n2 s2) alice
        (∃ w, IdealC H (CommitmentPublic.ofSignals (pubR H labelOf n2 s2)) w) =
        some (s3', out2) ∧
      out1 = 40 ∧ out2 = 60 ∧ out1 + out2 = 100 := by
  exact ⟨_, _, _, _, _, _, step1 H labelOf n1 s1 hc1,
    step2 H labelOf n1 s1 n2 s2 ctx hc1 hc2 hc12 hn, step4 H labelOf n1 s1 n2 s2 hnh,
    rfl, rfl, rfl⟩

end PPStatement.ConservationExample
