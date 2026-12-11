import PPStatement.Tree

/-!
# M1 and M2, proved

The two membership theorems for the tree model of `Tree.lean`.

`membershipSound` proves `MembershipSound h` (M1) and `membershipComplete` proves
`MembershipComplete h` (M2), for every `h`. Pure statement-side facts about the LeanIMT model in
`PPStatement.Tree`.
-/

namespace PPStatement

universe u
variable {F : Type u}

/-! ## Equation lemmas -/

theorem levelUp_cons_cons (h : F → F → F) (a b : F) (rest : List F) :
    levelUp h (a :: b :: rest) = h a b :: levelUp h rest := rfl

theorem imtRoot_cons_cons (h : F → F → F) (a b : F) (rest : List F) :
    imtRoot h (a :: b :: rest) = imtRoot h (levelUp h (a :: b :: rest)) := by
  rw [imtRoot, levelUp_cons_cons]

theorem imtPairs_cons_cons (h : F → F → F) (a b : F) (rest : List F) :
    imtPairs h (a :: b :: rest) =
      levelPairs (a :: b :: rest) ++ imtPairs h (levelUp h (a :: b :: rest)) := by
  rw [imtPairs, levelUp_cons_cons, levelPairs]

/-! ## One level -/

theorem mem_levelUp (h : F → F → F) :
    ∀ (l : List F) (x : F), x ∈ levelUp h l → x ∈ l ∨ ∃ q ∈ levelPairs l, h q.1 q.2 = x
  | a :: b :: rest, x, hx => by
      rw [levelUp_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr ⟨(a, b), by simp [levelPairs], rfl⟩
      · rcases mem_levelUp h rest x hx with hx | ⟨q, hq, hqx⟩
        · exact Or.inl (by simp [hx])
        · exact Or.inr ⟨q, by simp [levelPairs, hq], hqx⟩
  | [], x, hx => Or.inl hx
  | [_], x, hx => Or.inl hx

theorem mem_levelPairs :
    ∀ (l : List F) (q : F × F), q ∈ levelPairs l → q.1 ∈ l ∧ q.2 ∈ l
  | a :: b :: rest, q, hq => by
      simp only [levelPairs, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp
      · have := mem_levelPairs rest q hq
        simp [this]
  | [], q, hq => by simp [levelPairs] at hq
  | [_], q, hq => by simp [levelPairs] at hq

theorem length_levelUp (h : F → F → F) :
    ∀ l : List F, (levelUp h l).length = (l.length + 1) / 2
  | a :: b :: rest => by
      rw [levelUp_cons_cons]
      simp only [List.length_cons, length_levelUp h rest]
      omega
  | [] => by simp [levelUp]
  | [_] => by simp [levelUp]

/-! ## M1 -/

/-- A node of the tree: a leaf, or the hash of a pair hashed while building the root. -/
def IsNode (h : F → F → F) (L : List F) (x : F) : Prop :=
  x ∈ L ∨ ∃ q ∈ imtPairs h L, h q.1 q.2 = x

theorem isNode_of_levelUp (h : F → F → F) (a b : F) (rest : List F) (x : F)
    (hx : IsNode h (levelUp h (a :: b :: rest)) x) : IsNode h (a :: b :: rest) x := by
  rcases hx with hx | ⟨q, hq, hqx⟩
  · rcases mem_levelUp h _ x hx with hx | ⟨q, hq, hqx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨q, by rw [imtPairs_cons_cons]; exact List.mem_append_left _ hq, hqx⟩
  · exact Or.inr ⟨q, by rw [imtPairs_cons_cons]; exact List.mem_append_right _ hq, hqx⟩

theorem root_isNode (h : F → F → F) :
    ∀ (L : List F) (R : F), imtRoot h L = some R → IsNode h L R
  | [], R, hR => by simp [imtRoot] at hR
  | [a], R, hR => by
      simp only [imtRoot, Option.some.injEq] at hR
      exact Or.inl (by simp [hR])
  | a :: b :: rest, R, hR => by
      rw [imtRoot_cons_cons] at hR
      exact isNode_of_levelUp h a b rest R (root_isNode h _ R hR)
termination_by L => L.length
decreasing_by
  rw [levelUp_cons_cons]
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

theorem imtPairs_components (h : F → F → F) :
    ∀ (L : List F) (q : F × F), q ∈ imtPairs h L → IsNode h L q.1 ∧ IsNode h L q.2
  | [], q, hq => by simp [imtPairs] at hq
  | [_], q, hq => by simp [imtPairs] at hq
  | a :: b :: rest, q, hq => by
      rw [imtPairs_cons_cons, List.mem_append] at hq
      rcases hq with hq | hq
      · have := mem_levelPairs _ q hq
        exact ⟨Or.inl this.1, Or.inl this.2⟩
      · have := imtPairs_components h _ q hq
        exact ⟨isNode_of_levelUp h a b rest _ this.1, isNode_of_levelUp h a b rest _ this.2⟩
termination_by L => L.length
decreasing_by
  rw [levelUp_cons_cons]
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

/-- The path induction: if the end of a climb is a node, the start is a node or the path shows a
break of kind (b) or (c). -/
theorem climb_node (h : F → F → F) (L : List F) :
    ∀ (path : List (Step F)) (x : F), IsNode h L (climb h x path) →
      IsNode h L x ∨
      (∃ p ∈ pathPairs h x path, h p.1 p.2 ∈ L) ∨
      (∃ p ∈ pathPairs h x path, ∃ q ∈ imtPairs h L, p ≠ q ∧ h p.1 p.2 = h q.1 q.2)
  | [], x, hx => Or.inl hx
  | st :: rest, x, hx => by
      simp only [climb] at hx
      simp only [pathPairs, List.mem_cons]
      rcases climb_node h L rest _ hx with hy | ⟨p, hp, hpL⟩ | ⟨p, hp, q, hq, hne, heq⟩
      · rcases hy with hy | ⟨q, hq, hqy⟩
        · exact Or.inr (Or.inl ⟨st.pair x, Or.inl rfl, hy⟩)
        · by_cases hpq : st.pair x = q
          · subst hpq
            have hc := imtPairs_components h L _ hq
            left
            unfold Step.pair at hc
            split at hc
            · exact hc.1
            · exact hc.2
          · exact Or.inr (Or.inr ⟨st.pair x, Or.inl rfl, q, hq, hpq, hqy.symm⟩)
      · exact Or.inr (Or.inl ⟨p, Or.inr hp, hpL⟩)
      · exact Or.inr (Or.inr ⟨p, Or.inr hp, q, hq, hne, heq⟩)

theorem membershipSound (h : F → F → F) : MembershipSound h := by
  intro L x R path hR hclimb
  have hRn := root_isNode h L R hR
  rw [← hclimb] at hRn
  rcases climb_node h L path x hRn with (hx | hx) | hb | hc
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr hc))

/-! ## M2 -/

theorem climb_append (h : F → F → F) :
    ∀ (p q : List (Step F)) (x : F), climb h x (p ++ q) = climb h (climb h x p) q
  | [], _, _ => rfl
  | st :: rest, q, x => by
      simp only [List.cons_append, climb]
      exact climb_append h rest q _

theorem levelUp_step (h : F → F → F) :
    ∀ (l : List F) (x : F), x ∈ l →
      ∃ path : List (Step F), climb h x path ∈ levelUp h l ∧ path.length ≤ 1
  | a :: b :: rest, x, hx => by
      rw [levelUp_cons_cons]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨[⟨b, true⟩], by simp [climb, Step.pair], by simp⟩
      · exact ⟨[⟨a, false⟩], by simp [climb, Step.pair], by simp⟩
      · obtain ⟨path, hp, hlen⟩ := levelUp_step h rest x hx
        exact ⟨path, List.mem_cons_of_mem _ hp, hlen⟩
  | [], x, hx => ⟨[], hx, by simp⟩
  | [_], x, hx => ⟨[], hx, by simp⟩

theorem membershipComplete_aux (h : F → F → F) :
    ∀ (L : List F) (x R : F), imtRoot h L = some R → x ∈ L →
      ∃ path : List (Step F), climb h x path = R ∧ path.length ≤ imtDepth L.length
  | [], _, _, hR, _ => by simp [imtRoot] at hR
  | [a], x, R, hR, hx => by
      simp only [imtRoot, Option.some.injEq] at hR
      simp only [List.mem_singleton] at hx
      exact ⟨[], by simp [climb, hx, hR], by simp⟩
  | a :: b :: rest, x, R, hR, hx => by
      rw [imtRoot_cons_cons] at hR
      obtain ⟨p1, hp1, hlen1⟩ := levelUp_step h _ x hx
      obtain ⟨p2, hp2, hlen2⟩ := membershipComplete_aux h _ _ R hR hp1
      refine ⟨p1 ++ p2, by rw [climb_append, hp2], ?_⟩
      rw [length_levelUp] at hlen2
      have hd : imtDepth (a :: b :: rest).length =
          imtDepth (((a :: b :: rest).length + 1) / 2) + 1 := by
        unfold imtDepth
        rw [Nat.clog_of_two_le (by omega) (by simp)]
        rfl
      rw [hd, List.length_append]
      omega
termination_by L => L.length
decreasing_by
  rw [levelUp_cons_cons]
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

theorem membershipComplete (h : F → F → F) : MembershipComplete h :=
  membershipComplete_aux h

end PPStatement
