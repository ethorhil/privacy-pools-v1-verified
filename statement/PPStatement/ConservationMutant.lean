import PPStatement.Conservation
import PPStatement.Mutants

/-!
# Conservation leans on the guarantees: a wrong circuit creates money

With the acceptance predicate `Mutants.NoRange` (W1 to W5 except the
no-wrap-around part of W4), a two-call trace runs on the pool model: a deposit of 1, then a
withdrawal of 2 from that note. The pool pays out more than was paid in, and no named event of
`Break` happened. So `ConservationGlobal` fails for this predicate: the theorem uses W4's range.

The hash stays abstract. The trace needs three of its values to be usable leaves; they are the
hypotheses, by name: the deposit leaf is non-zero (`hc`), and the change leaf is non-zero (`hn`)
and differs from the deposit leaf (`hne`).
-/

namespace PPStatement

variable (H : Hashes)

namespace MutantTrace

/-- Every deposit gets label 1. -/
def labelOf : ℕ → F := fun _ => 1

/-- The deposit's precommitment, as the raw number the depositor sends. -/
noncomputable def pre : ℕ := (precommitment H 1 1).val

/-- The deposit leaf the pool computes: value 1, label 1, precommitment of nullifier 1, secret 1. -/
def leaf : F := commitment H 1 1 1 1

/-- The withdrawal's witness: it spends the note (1, 1, 1, 1), new nullifier 2, new secret 1, empty
paths (a one-leaf tree's root is its leaf; the ASP root is the label itself). -/
def w : WithdrawWitness := ⟨1, 1, 1, 1, 2, 1, [], []⟩

/-- The change leaf: value `1 - 2`, which wraps around in the field. -/
def change : F := commitment H (1 - 2) 1 2 1

/-- The withdrawal's public signals: insert the change leaf, spend `h1 1`, pay 2, state root the
deposit leaf, ASP root 1, depths and context 0. -/
def pub : Fin 8 → F := ![change H, nullifierHash H 1, 2, leaf H, 0, 1, 0, 0]

/-- The trace. -/
noncomputable def tr : List (PoolStep Unit) :=
  [.deposit () 1 (pre H), .withdraw (pub H) True True 1 True w]


/-- `(2 : F).val = 2`. -/
theorem two_val : (2 : F).val = 2 := by
  rw [show (2:F) = ((2:ℕ):F) by norm_num, ZMod.val_natCast]; norm_num [SNARK_SCALAR_FIELD]

/-- The trace runs: the deposit pays in 1, the withdrawal pays out 2. -/
theorem run (hc : leaf H ≠ 0) (hn : change H ≠ 0) (hne : change H ≠ leaf H) :
    ∃ s, Run H labelOf (tr H) s 1 2 := by
  classical
  have hp : (((pre H : ℕ)) : F) = precommitment H 1 1 := by simp [pre]
  have hl : H.h3 1 1 (precommitment H 1 1) = leaf H := rfl
  have hc' : H.h3 1 1 (precommitment H 1 1) ≠ 0 := hc
  let t1 := IMT.push H IMT.empty (leaf H)
  have t1d : t1.depth = 0 := by simp [t1, IMT.push, IMT.empty]
  have t1r : t1.root = leaf H := by
    simp [t1, IMT.push, IMT.empty, IMT.root, insertClimb]
  have t1l : t1.leaves = [leaf H] := by simp [t1, IMT.push, IMT.empty]
  let s1 : PoolState Unit :=
    { nonce := 1, dead := false, roots := Function.update (fun _ => 0) 1 (leaf H),
      currentRootIndex := 1, tree := t1, spent := ∅,
      depositors := Function.update (fun _ => none) 1 (some ()) }
  have h1 : PoolStep.exec H labelOf (PoolState.initial (Addr := Unit))
      (PoolStep.deposit () 1 (pre H)) = some (s1, 1, 0) := by
    simp [PoolStep.exec, PoolState.deposit, PoolState.insertLeaf, IMT.insert, PoolState.initial,
      hp, labelOf, hl, hc, IMT.empty, IMT.push, IMT.root, insertClimb, MAX_TREE_DEPTH,
      ROOT_HISTORY_SIZE, s1, t1]
  have k3 : s1.isKnownRoot (pub H 3) :=
    ⟨by simpa [pub] using hc, 1, by norm_num [ROOT_HISTORY_SIZE], by simp [s1, pub]⟩
  obtain ⟨s2, h2⟩ : ∃ s2, PoolStep.exec H labelOf s1
      (PoolStep.withdraw (pub H) True True 1 True w) = some (s2, 0, 2) := by
    simp only [PoolStep.exec, PoolState.withdraw]
    simp [k3, pub, s1, t1, PoolState.spend, PoolState.insertLeaf, IMT.insert, IMT.push, IMT.empty,
      MAX_TREE_DEPTH, hn, hne, two_val]
    exact k3
  exact ⟨s2, Run.snoc (Run.snoc (Run.nil (H := H) (labelOf := labelOf)) h1) h2⟩

/-- `NoRange` accepts the withdrawal's witness. -/
theorem accepted (CAccepts : CommitmentPublic → CommitmentWitness → Prop) :
    TraceAccepted (Mutants.NoRange H) CAccepts (tr H) := by
  intro st hst
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl
  · trivial
  · intro _
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rfl
    · decide

/-- No named event happened. -/
theorem noBreak : ¬ Break H labelOf (tr H) := by
  rintro (⟨tr1, tr2, pub', so, co, asp, ver, w', htr, S, hS, hroot, hb⟩ |
    ⟨tr1, st, tr2, htr, c, v, l, n, s, hsp, e, he, hec, hlc⟩ |
    ⟨tr1, st1, tr2, st2, tr3, htr, c, v, l, n, s, v', l', n', s', h1, h2, hoc⟩)
  · rcases tr1 with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp [tr] at htr
    obtain ⟨rfl, ⟨rfl, -, -, -, -, rfl⟩, rfl⟩ := htr
    have hpre : S <+: [leaf H] := by simpa [book, Book.step, labelOf, leaf, commitment, pre] using hS
    have hS' : S = [] ∨ S = [leaf H] := by
      rcases List.prefix_iff_eq_take.mp hpre with h
      rcases S with _ | ⟨a, _ | ⟨b, r⟩⟩
      · simp
      · simp at h; simp [h]
      · simp at h
    rcases hS' with rfl | rfl
    · simp [imtRoot] at hroot
    · simp [PathBreak, imtPairs, pathPairs, w] at hb
  · rcases tr1 with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp [tr] at htr
    · obtain ⟨rfl, rfl⟩ := htr
      simp [PoolStep.spendOf] at hsp
    · obtain ⟨rfl, rfl, rfl⟩ := htr
      simp [PoolStep.spendOf, w] at hsp
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsp
      simp [book, Book.step] at he
      subst he
      have hp : (((pre H : ℕ)) : F) = precommitment H 1 1 := by simp [pre]
      simp [LeafCollides, labelOf, hp] at hlc
  · rcases tr1 with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> rcases tr2 with _ | ⟨z, t⟩ <;> simp [tr] at htr
    obtain ⟨rfl, rfl, -⟩ := htr
    simp [PoolStep.spendOf] at h1

end MutantTrace

open MutantTrace in
/-- Under `NoRange` the pool pays out 2 after 1 was paid in, and no event of `Break` happened. -/
theorem noRange_creates_money (CAccepts : CommitmentPublic → CommitmentWitness → Prop)
    (hc : leaf H ≠ 0) (hn : change H ≠ 0) (hne : change H ≠ leaf H) :
    ∃ s, Run H labelOf (tr H) s 1 2 ∧ TraceAccepted (Mutants.NoRange H) CAccepts (tr H) ∧
      ¬ Break H labelOf (tr H) := by
  obtain ⟨s, hs⟩ := MutantTrace.run H hc hn hne
  exact ⟨s, hs, MutantTrace.accepted H CAccepts, MutantTrace.noBreak H⟩

open MutantTrace in
/-- So global conservation fails for `NoRange`. -/
theorem noRange_not_conserved (CAccepts : CommitmentPublic → CommitmentWitness → Prop)
    (hc : leaf H ≠ 0) (hn : change H ≠ 0) (hne : change H ≠ leaf H) :
    ¬ ConservationGlobal (Addr := Unit) H (Mutants.NoRange H) CAccepts := by
  intro hg
  obtain ⟨s, hrun, hacc, hb⟩ := noRange_creates_money H CAccepts hc hn hne
  rcases hg labelOf (tr H) s 1 2 hrun hacc with h | h
  · omega
  · exact hb h

end PPStatement
