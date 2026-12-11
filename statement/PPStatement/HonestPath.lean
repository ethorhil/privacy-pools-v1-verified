import PPStatement.Withdraw

/-!
# The honest path consists of tree nodes

`membershipComplete` gives some path from a leaf to the root with at most `imtDepth` steps. Here
the path is the honest one: every pair it hashes is a pair hashed while building the tree
(`membershipComplete_pairs`), and, when the tree has no zero node, no sibling on it is zero
(`honestPath_nonzero`).
-/

namespace PPStatement

section Generic

universe u
variable {F : Type u}

/-- The pairs hashed along two paths in a row. -/
theorem pathPairs_append (h : F → F → F) :
    ∀ (p q : List (Step F)) (x : F),
      pathPairs h x (p ++ q) = pathPairs h x p ++ pathPairs h (climb h x p) q
  | [], _, _ => rfl
  | st :: rest, q, x => by
      simp only [List.cons_append, pathPairs, climb]
      rw [pathPairs_append h rest q _]

/-- One level up, with the pair hashed: a node of `l` reaches its parent in at most one step,
and that step hashes a pair of the level. -/
theorem levelUp_step_pairs (h : F → F → F) :
    ∀ (l : List F) (x : F), x ∈ l →
      ∃ path : List (Step F), climb h x path ∈ levelUp h l ∧ path.length ≤ 1 ∧
        ∀ p ∈ pathPairs h x path, p ∈ levelPairs l
  | a :: b :: rest, x, hx => by
      rw [levelUp_cons_cons]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨[⟨b, true⟩], by simp [climb, Step.pair], by simp,
          by simp [pathPairs, Step.pair, levelPairs]⟩
      · exact ⟨[⟨a, false⟩], by simp [climb, Step.pair], by simp,
          by simp [pathPairs, Step.pair, levelPairs]⟩
      · obtain ⟨path, hp, hlen, hpairs⟩ := levelUp_step_pairs h rest x hx
        exact ⟨path, List.mem_cons_of_mem _ hp, hlen, fun p hp' => by
          simp [levelPairs, hpairs p hp']⟩
  | [], x, hx => ⟨[], hx, by simp, by simp [pathPairs]⟩
  | [_], x, hx => ⟨[], hx, by simp, by simp [pathPairs]⟩

/-- M2 with the honest path: every leaf has a path to the root with at most `imtDepth` steps,
and every pair hashed along it is a pair hashed while building the tree. -/
theorem membershipComplete_pairs (h : F → F → F) :
    ∀ (L : List F) (x R : F), imtRoot h L = some R → x ∈ L →
      ∃ path : List (Step F), climb h x path = R ∧ path.length ≤ imtDepth L.length ∧
        ∀ p ∈ pathPairs h x path, p ∈ imtPairs h L
  | [], _, _, hR, _ => by simp [imtRoot] at hR
  | [a], x, R, hR, hx => by
      simp only [imtRoot, Option.some.injEq] at hR
      simp only [List.mem_singleton] at hx
      exact ⟨[], by simp [climb, hx, hR], by simp, by simp [pathPairs]⟩
  | a :: b :: rest, x, R, hR, hx => by
      rw [imtRoot_cons_cons] at hR
      obtain ⟨p1, hp1, hlen1, hpairs1⟩ := levelUp_step_pairs h _ x hx
      obtain ⟨p2, hp2, hlen2, hpairs2⟩ := membershipComplete_pairs h _ _ R hR hp1
      refine ⟨p1 ++ p2, by rw [climb_append, hp2], ?_, ?_⟩
      · rw [length_levelUp] at hlen2
        have hd : imtDepth (a :: b :: rest).length =
            imtDepth (((a :: b :: rest).length + 1) / 2) + 1 := by
          unfold imtDepth
          rw [Nat.clog_of_two_le (by omega) (by simp)]
          rfl
        rw [hd, List.length_append]
        omega
      · intro p hp
        rw [pathPairs_append, List.mem_append] at hp
        rw [imtPairs_cons_cons, List.mem_append]
        rcases hp with hp | hp
        · exact Or.inl (hpairs1 p hp)
        · exact Or.inr (hpairs2 p hp)
termination_by L => L.length
decreasing_by
  rw [levelUp_cons_cons]
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

/-- The sibling of every step of a path is a component of a pair hashed along the path. -/
theorem sibling_mem_pathPairs (h : F → F → F) :
    ∀ (path : List (Step F)) (x : F) (st : Step F), st ∈ path →
      ∃ p ∈ pathPairs h x path, p.1 = st.sibling ∨ p.2 = st.sibling
  | [], _, _, hst => by simp at hst
  | s :: rest, x, st, hst => by
      simp only [List.mem_cons] at hst
      simp only [pathPairs, List.mem_cons]
      rcases hst with rfl | hst
      · refine ⟨st.pair x, Or.inl rfl, ?_⟩
        unfold Step.pair
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · obtain ⟨p, hp, hps⟩ := sibling_mem_pathPairs h rest _ st hst
        exact ⟨p, Or.inr hp, hps⟩

end Generic

/-- The honest path, nonzero: under `NoZeroNode`, every leaf has a path to the root with at most
`imtDepth` steps, hashing only pairs of the tree, and no sibling on it is zero. -/
theorem honestPath_nonzero (h : F → F → F) (L : List F) (x R : F) :
    imtRoot h L = some R → x ∈ L → NoZeroNode h L →
      ∃ path : List (Step F), climb h x path = R ∧ path.length ≤ imtDepth L.length ∧
        (∀ p ∈ pathPairs h x path, p ∈ imtPairs h L) ∧ ∀ st ∈ path, st.sibling ≠ 0 := by
  intro hR hx hnz
  obtain ⟨path, hclimb, hlen, hpairs⟩ := membershipComplete_pairs h L x R hR hx
  refine ⟨path, hclimb, hlen, hpairs, ?_⟩
  intro st hst
  obtain ⟨p, hp, hps⟩ := sibling_mem_pathPairs h path x st hst
  have hc := imtPairs_components h L p (hpairs p hp)
  have node_ne : ∀ y, IsNode h L y → y ≠ 0 := by
    rintro y (hy | ⟨q, hq, rfl⟩)
    · rintro rfl
      exact hnz.1 hy
    · exact hnz.2 q hq
  rcases hps with hps | hps
  · rw [← hps]
    exact node_ne _ hc.1
  · rw [← hps]
    exact node_ne _ hc.2

end PPStatement
