import PPStatement.Conservation

/-!
# Conservation: what a run does to the pool state

Facts about `Run` that use only the contract model (`Contract.lean`) and the book
(`Conservation.lean`), not the circuit: the pool's tree is the LeanIMT of the book's leaves, every
stored root is the root of a non-empty prefix of them, the spent set is the set of nullifier
hashes the trace's spend calls published, and so on (`RunInv`). Plus what a successful call
checked (`exec_*_some`).
-/

namespace PPStatement

variable (H : Hashes) {Addr : Type}

/-- The leaves of the book, in insertion order. -/
def ledgerLeaves (labelOf : ℕ → F) (tr : List (PoolStep Addr)) : List F :=
  (book H labelOf tr).ledger.map Entry.leaf

/-- The nullifier hash a spend call publishes: signal 1 of either proof. -/
def PoolStep.spentHash : PoolStep Addr → Option F
  | .deposit .. => none
  | .withdraw pub .. => some (pub 1)
  | .ragequit pub .. => some (pub 1)

/-- What a run keeps true of the pool state. -/
structure RunInv (labelOf : ℕ → F) (tr : List (PoolStep Addr)) (s : PoolState Addr)
    (pin pout : ℕ) : Prop where
  nonce : s.nonce = (book H labelOf tr).deposits.length
  tree : s.tree = IMT.pushAll H (ledgerLeaves H labelOf tr)
  nodup : (ledgerLeaves H labelOf tr).Nodup
  nonzero : (0 : F) ∉ ledgerLeaves H labelOf tr
  roots : ∀ i, s.roots i = 0 ∨ ∃ k, 0 < k ∧ k ≤ (ledgerLeaves H labelOf tr).length ∧
    s.roots i = leanRoot H ((ledgerLeaves H labelOf tr).take k)
  pin : pin = ((book H labelOf tr).deposits.map (fun x => x.2.1)).sum
  pout : pout = ((book H labelOf tr).charges.map (fun c => c.2.paid)).sum
  depositors : ∀ l a, s.depositors l = some a →
    ∃ (i : ℕ) (x : Addr × ℕ × F), (book H labelOf tr).deposits[i]? = some x ∧ x.1 = a ∧ x.2.2 = l
  spent : ∀ n, n ∈ s.spent ↔ ∃ c ∈ (book H labelOf tr).charges, c.2.spentHash = some n
  depLabel : ∀ (i : ℕ) (x : Addr × ℕ × F), (book H labelOf tr).deposits[i]? = some x → x.2.2 = labelOf (i + 1)
  depValue : ∀ x ∈ (book H labelOf tr).deposits, x.2.1 < 2 ^ 128 - 1

/-- The book of a trace extended by one call. -/
theorem book_snoc (labelOf : ℕ → F) (tr : List (PoolStep Addr)) (st : PoolStep Addr) :
    book H labelOf (tr ++ [st]) = Book.step H labelOf (book H labelOf tr) st := by
  simp [book, List.foldl_append]


/-! ### Helpers -/

theorem IMT.foldl_push_leaves (L : List F) (t : IMT) :
    (L.foldl (IMT.push H) t).leaves = t.leaves ++ L := by
  induction L generalizing t with
  | nil => simp
  | cons x L ih => simp [List.foldl, ih, IMT.push]

theorem IMT.pushAll_snoc (L : List F) (x : F) :
    IMT.pushAll H (L ++ [x]) = IMT.push H (IMT.pushAll H L) x := by
  simp [IMT.pushAll, List.foldl_append]

/-- Pushing leaves records them in order. -/
theorem pushAll_leaves (L : List F) : (IMT.pushAll H L).leaves = L := by
  simp [IMT.pushAll, IMT.foldl_push_leaves, IMT.empty]

theorem PoolState.insertLeaf_some {s s' : PoolState Addr} {x : F}
    (h : s.insertLeaf H x = some s') :
    x ≠ 0 ∧ x ∉ s.tree.leaves ∧ s'.tree = s.tree.push H x ∧ s'.nonce = s.nonce ∧
    s'.spent = s.spent ∧ s'.depositors = s.depositors ∧
    ∃ j, s'.roots = Function.update s.roots j (s.tree.push H x).root := by
  unfold PoolState.insertLeaf IMT.insert at h
  by_cases hx : x = 0 ∨ x ∈ s.tree.leaves
  · simp [hx] at h
  · simp only [hx, ↓reduceIte] at h
    split_ifs at h
    cases h
    simp only [not_or] at hx
    exact ⟨hx.1, hx.2, rfl, rfl, rfl, rfl, _, rfl⟩

theorem PoolState.spend_some {s s' : PoolState Addr} {n : F} (h : s.spend n = some s') :
    n ∉ s.spent ∧ s' = { s with spent := insert n s.spent } := by
  unfold PoolState.spend at h
  split_ifs at h with hn
  exact ⟨hn, (Option.some.inj h).symm⟩

theorem PoolState.deposit_some {labelOf : ℕ → F} {s : PoolState Addr} {d : Addr} {v p : ℕ}
    {r : PoolState Addr × F} (h : PoolState.deposit H labelOf s d v p = some r) :
    s.dead = false ∧ v < 2 ^ 128 - 1 ∧
    H.h3 (v : F) (labelOf (s.nonce + 1)) (p : F) ≠ 0 ∧
    H.h3 (v : F) (labelOf (s.nonce + 1)) (p : F) ∉ s.tree.leaves ∧
    r.1.tree = s.tree.push H (H.h3 (v : F) (labelOf (s.nonce + 1)) (p : F)) ∧
    r.1.nonce = s.nonce + 1 ∧ r.1.spent = s.spent ∧
    r.1.depositors = Function.update s.depositors (labelOf (s.nonce + 1)) (some d) ∧
    ∃ j, r.1.roots = Function.update s.roots j
      (s.tree.push H (H.h3 (v : F) (labelOf (s.nonce + 1)) (p : F))).root := by
  unfold PoolState.deposit at h
  split_ifs at h with h1 h2
  obtain ⟨s2, hs2, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨a1, a2, a3, a4, a5, a6, j, a7⟩ := PoolState.insertLeaf_some H hs2
  refine ⟨by simpa using h1, by omega, a1, a2, a3, a4, a5, a6, j, a7⟩

theorem PoolState.withdraw_some {s : PoolState Addr} {pub : Fin 8 → F}
    {so co : Prop} {asp : F} {ver : Prop} {r : PoolState Addr × ℕ}
    (h : PoolState.withdraw H s pub so co asp ver = some r) :
    so ∧ co ∧ s.isKnownRoot (pub 3) ∧ pub 5 = asp ∧ ver ∧ pub 1 ∉ s.spent ∧
    r.2 = (pub 2).val ∧
    ({ s with spent := insert (pub 1) s.spent } : PoolState Addr).insertLeaf H (pub 0)
      = some r.1 := by
  unfold PoolState.withdraw at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  split at h
  · simp at h
  · rename_i s1 hs1
    obtain ⟨hn, rfl⟩ := PoolState.spend_some hs1
    obtain ⟨s2, hs2, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨h1, h2, h4, not_not.mp h5, h6, hn, rfl, hs2⟩

theorem PoolState.ragequit_some {s : PoolState Addr} {pub : Fin 4 → F} {sender : Addr}
    {ver : Prop} {r : PoolState Addr × ℕ}
    (h : PoolState.ragequit s pub sender ver = some r) :
    s.depositors (pub 3) = some sender ∧ ver ∧ pub 0 ∈ s.tree.leaves ∧ pub 1 ∉ s.spent ∧
    r.2 = (pub 2).val ∧ r.1 = { s with spent := insert (pub 1) s.spent } := by
  unfold PoolState.ragequit at h
  split_ifs at h with h1 h2 h3
  obtain ⟨s1, hs1, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hn, rfl⟩ := PoolState.spend_some hs1
  exact ⟨not_not.mp h1, h2, h3, hn, rfl, rfl⟩

theorem getElem?_snoc_eq_some {α : Type} {L : List α} {y x : α} {i : ℕ}
    (h : (L ++ [y])[i]? = some x) : L[i]? = some x ∨ (i = L.length ∧ x = y) := by
  rcases lt_trichotomy i L.length with hi | hi | hi
  · left
    rwa [List.getElem?_append_left hi] at h
  · right
    subst hi
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at h
    simp at h
    exact ⟨rfl, h.symm⟩
  · have : (L ++ [y]).length ≤ i := by simp; omega
    rw [List.getElem?_eq_none this] at h
    cases h

theorem getElem?_snoc_of_eq_some {α : Type} {L : List α} {y x : α} {i : ℕ}
    (h : L[i]? = some x) : (L ++ [y])[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

/-- A successful deposit: the pool's checks passed. -/
theorem exec_deposit_some {labelOf : ℕ → F} {s s' : PoolState Addr} {d : Addr} {v p i o : ℕ}
    (h : PoolStep.exec H labelOf s (.deposit d v p) = some (s', i, o)) :
    s.dead = false ∧ v < 2 ^ 128 - 1 ∧ i = v ∧ o = 0 := by
  simp only [PoolStep.exec, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r, hr, -, rfl, rfl⟩ := h
  obtain ⟨a1, a2, -⟩ := PoolState.deposit_some H hr
  exact ⟨a1, a2, rfl, rfl⟩

/-- A successful withdrawal: the pool's checks passed, and it paid signal 2. -/
theorem exec_withdraw_some {labelOf : ℕ → F} {s s' : PoolState Addr} {pub : Fin 8 → F}
    {so co ver : Prop} {asp : F} {w : WithdrawWitness} {i o : ℕ}
    (h : PoolStep.exec H labelOf s (.withdraw pub so co asp ver w) = some (s', i, o)) :
    so ∧ co ∧ s.isKnownRoot (pub 3) ∧ pub 5 = asp ∧ ver ∧ pub 1 ∉ s.spent ∧
    pub 0 ≠ 0 ∧ pub 0 ∉ s.tree.leaves ∧ i = 0 ∧ o = (pub 2).val := by
  simp only [PoolStep.exec, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r, hr, -, rfl, rfl⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := PoolState.withdraw_some H hr
  obtain ⟨b1, b2, -⟩ := PoolState.insertLeaf_some H a8
  exact ⟨a1, a2, a3, a4, a5, a6, b1, b2, rfl, a7⟩

/-- A successful ragequit: the pool's checks passed, and it paid signal 2. -/
theorem exec_ragequit_some {labelOf : ℕ → F} {s s' : PoolState Addr} {pub : Fin 4 → F}
    {sender : Addr} {ver : Prop} {w : CommitmentWitness} {i o : ℕ}
    (h : PoolStep.exec H labelOf s (.ragequit pub sender ver w) = some (s', i, o)) :
    s.depositors (pub 3) = some sender ∧ ver ∧ pub 0 ∈ s.tree.leaves ∧ pub 1 ∉ s.spent ∧
    i = 0 ∧ o = (pub 2).val := by
  simp only [PoolStep.exec, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r, hr, -, rfl, rfl⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := PoolState.ragequit_some hr
  exact ⟨a1, a2, a3, a4, rfl, a5⟩

/-- Appending one leaf keeps the tree, nodup, nonzero and roots parts of `RunInv`. -/
theorem leaf_step {L : List F} {t : IMT} {R R' : ℕ → F} {x : F} {j : ℕ}
    (ht : t = IMT.pushAll H L) (hnd : L.Nodup) (hnz : (0 : F) ∉ L)
    (hR : ∀ i, R i = 0 ∨ ∃ k, 0 < k ∧ k ≤ L.length ∧ R i = leanRoot H (L.take k))
    (hx0 : x ≠ 0) (hxL : x ∉ t.leaves) (hR' : R' = Function.update R j (t.push H x).root) :
    t.push H x = IMT.pushAll H (L ++ [x]) ∧ (L ++ [x]).Nodup ∧ (0 : F) ∉ L ++ [x] ∧
    ∀ i, R' i = 0 ∨ ∃ k, 0 < k ∧ k ≤ (L ++ [x]).length ∧
      R' i = leanRoot H ((L ++ [x]).take k) := by
  subst ht hR'
  rw [pushAll_leaves] at hxL
  refine ⟨(IMT.pushAll_snoc H L x).symm, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton x, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    rintro rfl
    exact hxL ha
  · simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnz, fun h => hx0 h.symm⟩
  · intro i
    by_cases hij : i = j
    · subst hij
      right
      refine ⟨L.length + 1, by omega, by simp, ?_⟩
      rw [Function.update_self, List.take_of_length_le (by simp), leanRoot,
        IMT.pushAll_snoc]
    · rw [Function.update_of_ne hij]
      rcases hR i with h0 | ⟨k, hk0, hkL, hk⟩
      · exact Or.inl h0
      · right
        refine ⟨k, hk0, by simp; omega, ?_⟩
        rw [hk, List.take_append_of_le_length hkL]

theorem spent_snoc (S : Finset F) (C : List (ℕ × PoolStep Addr)) (c0 : ℕ × PoolStep Addr)
    (m : F) (hc0 : c0.2.spentHash = some m)
    (hS : ∀ n, n ∈ S ↔ ∃ c ∈ C, c.2.spentHash = some n) :
    ∀ n, n ∈ insert m S ↔ ∃ c ∈ C ++ [c0], c.2.spentHash = some n := by
  intro n
  rw [Finset.mem_insert, hS]
  constructor
  · rintro (rfl | ⟨c, hc, h⟩)
    · exact ⟨c0, by simp, hc0⟩
    · exact ⟨c, by simp [hc], h⟩
  · rintro ⟨c, hc, h⟩
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact Or.inr ⟨c, hc, h⟩
    · rw [hc0] at h
      exact Or.inl (Option.some.inj h).symm

/-- Every run keeps `RunInv`. -/
theorem runInv {labelOf : ℕ → F} {tr : List (PoolStep Addr)} {s : PoolState Addr}
    {pin pout : ℕ} (h : Run H labelOf tr s pin pout) : RunInv H labelOf tr s pin pout := by
  induction h with
  | nil =>
    refine
      { nonce := rfl
        tree := rfl
        nodup := by simp [ledgerLeaves, book]
        nonzero := by simp [ledgerLeaves, book]
        roots := fun _ => Or.inl rfl
        pin := rfl
        pout := rfl
        depositors := ?_
        spent := ?_
        depLabel := ?_
        depValue := ?_ }
    · intro l a h; simp [PoolState.initial] at h
    · intro n; simp [PoolState.initial, book]
    · intro i x h; simp [book] at h
    · intro x h; simp [book] at h
  | @snoc tr s s' pin pout i o st hrun hexec ih =>
    cases st with
    | deposit d v p =>
      obtain ⟨-, -, hi, rfl⟩ := exec_deposit_some H hexec
      subst i
      simp only [PoolStep.exec, Option.map_eq_some_iff, Prod.mk.injEq] at hexec
      obtain ⟨r, hr, rfl, -, -⟩ := hexec
      obtain ⟨-, hv, hx0, hxL, htree, hnonce, hspent, hdep, j, hroots⟩ :=
        PoolState.deposit_some H hr
      rw [ih.nonce] at hx0 hxL htree hdep hroots
      have hL : ledgerLeaves H labelOf (tr ++ [.deposit d v p]) = ledgerLeaves H labelOf tr ++
          [H.h3 (v : F) (labelOf ((book H labelOf tr).deposits.length + 1)) (p : F)] := by
        simp [ledgerLeaves, book_snoc, Book.step]
      obtain ⟨t1, t2, t3, t4⟩ :=
        leaf_step H ih.tree ih.nodup ih.nonzero ih.roots hx0 hxL hroots
      refine
        { nonce := ?_, tree := ?_, nodup := ?_, nonzero := ?_, roots := ?_, pin := ?_,
          pout := ?_, depositors := ?_, spent := ?_, depLabel := ?_, depValue := ?_ }
      · rw [hnonce, ih.nonce, book_snoc]; simp [Book.step]
      · rw [hL, htree, t1]
      · rw [hL]; exact t2
      · rw [hL]; exact t3
      · rw [hL]; exact t4
      · rw [ih.pin, book_snoc]; simp [Book.step]
      · rw [ih.pout, book_snoc]; simp [Book.step]
      · intro l a hla
        rw [hdep] at hla
        rw [book_snoc]
        by_cases hl : l = labelOf ((book H labelOf tr).deposits.length + 1)
        · subst hl
          rw [Function.update_self] at hla
          refine ⟨(book H labelOf tr).deposits.length,
            (d, v, labelOf ((book H labelOf tr).deposits.length + 1)), ?_, ?_, rfl⟩
          · simp [Book.step]
          · simpa using hla
        · rw [Function.update_of_ne hl] at hla
          obtain ⟨k, x, hx, h1, h2⟩ := ih.depositors l a hla
          exact ⟨k, x, getElem?_snoc_of_eq_some hx, h1, h2⟩
      · intro n
        rw [hspent, ih.spent, book_snoc]
        simp [Book.step]
      · intro k x hx
        rw [book_snoc] at hx
        rcases getElem?_snoc_eq_some hx with hx | ⟨rfl, rfl⟩
        · exact ih.depLabel k x hx
        · rfl
      · intro x hx
        rw [book_snoc] at hx
        simp only [Book.step, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ih.depValue x hx
        · exact hv
    | withdraw pub so co asp ver w =>
      obtain ⟨-, -, -, -, -, -, -, -, rfl, rfl⟩ := exec_withdraw_some H hexec
      simp only [PoolStep.exec, Option.map_eq_some_iff, Prod.mk.injEq] at hexec
      obtain ⟨r, hr, rfl, -, -⟩ := hexec
      obtain ⟨-, -, -, -, -, -, -, a8⟩ := PoolState.withdraw_some H hr
      obtain ⟨hx0, hxL, htree, hnonce, hspent, hdep, j, hroots⟩ :=
        PoolState.insertLeaf_some H a8
      have hL : ledgerLeaves H labelOf (tr ++ [.withdraw pub so co asp ver w]) =
          ledgerLeaves H labelOf tr ++ [pub 0] := by
        simp [ledgerLeaves, book_snoc, Book.step]
      obtain ⟨t1, t2, t3, t4⟩ :=
        leaf_step H ih.tree ih.nodup ih.nonzero ih.roots hx0 hxL hroots
      refine
        { nonce := ?_, tree := ?_, nodup := ?_, nonzero := ?_, roots := ?_, pin := ?_,
          pout := ?_, depositors := ?_, spent := ?_, depLabel := ?_, depValue := ?_ }
      · rw [hnonce, book_snoc]; simpa [Book.step] using ih.nonce
      · rw [hL, htree, ← t1]
      · rw [hL]; exact t2
      · rw [hL]; exact t3
      · rw [hL]; exact t4
      · rw [book_snoc]; simpa [Book.step] using ih.pin
      · rw [ih.pout, book_snoc]; simp [Book.step, PoolStep.paid]
      · intro l a hla
        rw [hdep] at hla
        rw [book_snoc]
        simpa [Book.step] using ih.depositors l a hla
      · intro n
        rw [hspent, book_snoc]
        exact spent_snoc _ _ _ _ rfl ih.spent n
      · intro k x hx
        rw [book_snoc] at hx
        exact ih.depLabel k x (by simpa [Book.step] using hx)
      · intro x hx
        rw [book_snoc] at hx
        exact ih.depValue x (by simpa [Book.step] using hx)
    | ragequit pub sender ver w =>
      obtain ⟨-, -, -, -, rfl, rfl⟩ := exec_ragequit_some H hexec
      simp only [PoolStep.exec, Option.map_eq_some_iff, Prod.mk.injEq] at hexec
      obtain ⟨r, hr, rfl, -, -⟩ := hexec
      obtain ⟨-, -, -, -, -, hr1⟩ := PoolState.ragequit_some hr
      rw [hr1]
      have hL : ledgerLeaves H labelOf (tr ++ [.ragequit pub sender ver w]) =
          ledgerLeaves H labelOf tr := by
        simp [ledgerLeaves, book_snoc, Book.step]
      refine
        { nonce := ?_, tree := ?_, nodup := ?_, nonzero := ?_, roots := ?_, pin := ?_,
          pout := ?_, depositors := ?_, spent := ?_, depLabel := ?_, depValue := ?_ }
      · rw [book_snoc]; simpa [Book.step] using ih.nonce
      · rw [hL]; exact ih.tree
      · rw [hL]; exact ih.nodup
      · rw [hL]; exact ih.nonzero
      · rw [hL]; exact ih.roots
      · rw [book_snoc]; simpa [Book.step] using ih.pin
      · rw [ih.pout, book_snoc]; simp [Book.step, PoolStep.paid]
      · intro l a hla
        rw [book_snoc]
        simpa [Book.step] using ih.depositors l a hla
      · intro n
        rw [book_snoc]
        exact spent_snoc _ _ _ _ rfl ih.spent n
      · intro k x hx
        rw [book_snoc] at hx
        exact ih.depLabel k x (by simpa [Book.step] using hx)
      · intro x hx
        rw [book_snoc] at hx
        exact ih.depValue x (by simpa [Book.step] using hx)

end PPStatement
