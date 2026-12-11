import PPStatement.Conservation
import PPStatement.ConservationExample

/-!
# The worked example as a trace of `Conservation.lean`

The trace of `ConservationExample.lean` (deposit 100, withdraw 40, ragequit 60) as a list
of `PoolStep`s. On it, every hypothesis of `ConservationGlobal` and `ConservationPerDeposit` holds
(`Run`, `TraceAccepted` with `IdealW`/`IdealC`), and none of the named exceptions happens
(`¬ Break`, `¬ LabelRepeat`). So the two theorems say something about this trace: the
conclusions are forced, not escaped. The book charges both payouts to the one deposit, 40 + 60 =
100 = its value, so the per-deposit bound is reached exactly.

Hypotheses on the hash: the same five named facts as `ConservationExample.lean`, about values of
this trace only.
-/

namespace PPStatement.ConservationExample

open PPStatement

variable (H : Hashes) (labelOf : ℕ → F) (n1 s1 n2 s2 : F) (ctx : F)

/-- The three calls. -/
noncomputable def trace : List (PoolStep Bool) :=
  [ .deposit alice 100 (H.h2 n1 s1).val,
    .withdraw (pubW H labelOf n1 s1 n2 s2 ctx) True True (ℓ labelOf)
      (∃ w, IdealW H (WithdrawPublic.ofSignals (pubW H labelOf n1 s1 n2 s2 ctx)) w)
      (witW labelOf n1 s1 n2 s2),
    .ragequit (pubR H labelOf n2 s2) alice
      (∃ w, IdealC H (CommitmentPublic.ofSignals (pubR H labelOf n2 s2)) w) (witR n2 s2) ]

/-- The trace runs: 100 paid in, 100 paid out, final state `st3`. -/
theorem trace_run (hc1 : c1 H labelOf n1 s1 ≠ 0) (hc2 : c2 H labelOf n2 s2 ≠ 0)
    (hc12 : c2 H labelOf n2 s2 ≠ c1 H labelOf n1 s1) (hn : n2 ≠ n1)
    (hnh : nullifierHash H n2 ≠ nullifierHash H n1) :
    Run H labelOf (trace H labelOf n1 s1 n2 s2 ctx) (st3 H labelOf n1 s1 n2 s2) 100 100 := by
  have h1 : PoolStep.exec H labelOf (PoolState.initial : PoolState Bool)
      (PoolStep.deposit alice 100 (H.h2 n1 s1).val) = some (st1 H labelOf n1 s1, 100, 0) := by
    exact congrArg (Option.map fun r => (r.1, (100 : ℕ), (0 : ℕ))) (step1 H labelOf n1 s1 hc1)
  have h2 : PoolStep.exec H labelOf (st1 H labelOf n1 s1)
      (PoolStep.withdraw (pubW H labelOf n1 s1 n2 s2 ctx) True True (ℓ labelOf)
        (∃ w, IdealW H (WithdrawPublic.ofSignals (pubW H labelOf n1 s1 n2 s2 ctx)) w)
        (witW labelOf n1 s1 n2 s2)) = some (st2 H labelOf n1 s1 n2 s2, 0, 40) := by
    exact congrArg (Option.map fun r => (r.1, (0 : ℕ), r.2))
        (step2 H labelOf n1 s1 n2 s2 ctx hc1 hc2 hc12 hn)
  have h3 : PoolStep.exec H labelOf (st2 H labelOf n1 s1 n2 s2)
      (PoolStep.ragequit (pubR H labelOf n2 s2) alice
        (∃ w, IdealC H (CommitmentPublic.ofSignals (pubR H labelOf n2 s2)) w) (witR n2 s2)) =
      some (st3 H labelOf n1 s1 n2 s2, 0, 60) := by
    exact congrArg (Option.map fun r => (r.1, (0 : ℕ), r.2)) (step4 H labelOf n1 s1 n2 s2 hnh)
  have h := Run.snoc (Run.snoc (Run.snoc (Run.nil (H := H) (labelOf := labelOf)) h1) h2) h3
  exact h

/-- S5a holds on the trace, with the ideal relations. -/
theorem trace_accepted (hn : n2 ≠ n1) :
    TraceAccepted (IdealW H) (IdealC H) (trace H labelOf n1 s1 n2 s2 ctx) := by
  intro st hst
  simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl
  · trivial
  · intro _
    exact witW_accepted H labelOf n1 s1 n2 s2 ctx hn
  · intro _
    exact ⟨rfl, rfl⟩

/-- No named hash event happens on the trace. -/
theorem trace_noBreak (hc12 : c2 H labelOf n2 s2 ≠ c1 H labelOf n1 s1) :
    ¬ Break H labelOf (trace H labelOf n1 s1 n2 s2 ctx) := by
  have hR0 : pubR H labelOf n2 s2 0 = c2 H labelOf n2 s2 := rfl
  have hR2 : pubR H labelOf n2 s2 2 = 60 := rfl
  have hR3 : pubR H labelOf n2 s2 3 = ℓ labelOf := rfl
  have hW2 : pubW H labelOf n1 s1 n2 s2 ctx 2 = 40 := rfl
  rintro (⟨tr1, tr2, pub', so, co, asp, ver, w', htr, S, hS, hroot, hb⟩ |
    ⟨tr1, st, tr2, htr, c, v, l, n, s, hsp, e, he, hec, hlc⟩ |
    ⟨tr1, st1, tr2, st2, tr3, htr, c, v, l, n, s, v', l', n', s', h1, h2, hoc⟩)
  · -- E1: the only withdrawal follows the deposit; its state path is empty
    rcases tr1 with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> simp [trace] at htr
    obtain ⟨rfl, ⟨rfl, -, -, -, -, rfl⟩, rfl⟩ := htr
    have hlen : S.length ≤ 1 := by
      have := hS.length_le
      simpa [book, Book.step] using this
    rcases S with _ | ⟨a, _ | ⟨b, S'⟩⟩
    · simp [imtRoot] at hroot
    · simp [PathBreak, imtPairs, pathPairs, witW] at hb
    · simp only [List.length_cons] at hlen
      omega
  · -- E2: both spends open their leaf as recorded
    rcases tr1 with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> simp [trace] at htr
    · obtain ⟨rfl, -⟩ := htr
      simp [PoolStep.spendOf] at hsp
    · obtain ⟨rfl, rfl, -⟩ := htr
      simp only [PoolStep.spendOf, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsp
      simp [book, Book.step] at he
      subst he
      simp [LeafCollides, witW, ℓ, precommitment] at hlc
    · obtain ⟨rfl, rfl, rfl, -⟩ := htr
      simp only [PoolStep.spendOf, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsp
      simp [book, Book.step] at he
      rcases he with rfl | rfl
      · exact hc12 (by simpa [c1, c2, commitment, precommitment, ℓ, hR0] using hec.symm)
      · norm_num [LeafCollides, witW, witR, hR2, hR3, hW2, ℓ] at hlc
  · -- E3: the two spends are of c1 and c2
    have m1 : st1 ∈ trace H labelOf n1 s1 n2 s2 ctx := by rw [htr]; simp
    have m2 : st2 ∈ trace H labelOf n1 s1 n2 s2 ctx := by rw [htr]; simp
    simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at m1 m2
    rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
      simp only [PoolStep.spendOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1 h2
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h2
      simp [OpeningsCollide] at hoc
    · exact hc12 (h2.1.trans h1.1.symm)
    · exact hc12 (h1.1.trans h2.1.symm)
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h2
      simp [OpeningsCollide] at hoc

/-- One deposit, so no label repeats. -/
theorem trace_noLabelRepeat : ¬ LabelRepeat H labelOf (trace H labelOf n1 s1 n2 s2 ctx) := by
  rintro ⟨i, j, hij, hj, -⟩
  simp [book, trace, Book.step] at hj
  omega

/-- The book: one deposit of 100 by Alice, both payouts charged to it, 100 in total. -/
theorem trace_book :
    (book H labelOf (trace H labelOf n1 s1 n2 s2 ctx)).deposits = [(alice, 100, ℓ labelOf)] ∧
    (book H labelOf (trace H labelOf n1 s1 n2 s2 ctx)).charges.map Prod.fst = [0, 0] ∧
    (book H labelOf (trace H labelOf n1 s1 n2 s2 ctx)).charged 0 = 100 ∧
    (book H labelOf (trace H labelOf n1 s1 n2 s2 ctx)).depositValue 0 = 100 := by
  have h0 : ∀ (L : List Entry) (c : F), (∀ e ∈ L, e.origin = 0) → originOf L c = 0 := by
    intro L c hL
    have key : ∀ o : Option Entry, (∀ e ∈ o, e.origin = 0) → (o.map Entry.origin).getD 0 = 0 := by
      rintro (_ | e) h
      · rfl
      · exact h e (by simp)
    exact key _ (fun e he => hL e (List.mem_of_find?_eq_some he))
  have hR2 : pubR H labelOf n2 s2 2 = 60 := rfl
  have hW2 : pubW H labelOf n1 s1 n2 s2 ctx 2 = 40 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [book, trace, Book.step, ℓ]
  · simp [book, trace, Book.step, h0]
  · simp [book, trace, Book.step, h0, Book.charged, PoolStep.paid, hW2, hR2, val_40, val_60]
  · simp [book, trace, Book.step, Book.depositValue]

end PPStatement.ConservationExample
