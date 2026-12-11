import PPStatement.ConservationRun
import PPStatement.Membership

/-!
# Conservation: the proofs

Proves `ConservationPerDeposit` and `ConservationGlobal` (`Conservation.lean`) from
`WithdrawSound` and `CommitmentSound`, using the run facts of `ConservationRun.lean`.

Proof. By induction on the run, every prefix either shows a `Break` (which persists when the trace
grows) or keeps the accounting invariant `Acc`: every leaf's recorded opening hashes to it and its
label is the label of its deposit; every charge spends a leaf of the book, with an opening that
hashes to it and the nullifier hash the call published; and for every deposit `d`, what is charged
to `d` plus the value of the unspent leaves descending from `d` is the value of `d`.
-/

namespace PPStatement

variable {H : Hashes} {Addr : Type}

/-! ## Helpers on the book -/

/-- The leaves the charges of a book spent. -/
def spentLeaves (H : Hashes) (b : Book Addr) : List F :=
  b.charges.filterMap (fun ch => (ch.2.spendOf H).map Prod.fst)

/-- The value of the leaves of `l` that descend from deposit `d` and are not in `S`. -/
def uval (S : List F) (d : ℕ) (l : List Entry) : ℕ :=
  (l.map (fun e => if e.origin = d ∧ e.leaf ∉ S then e.value.val else 0)).sum

theorem uval_nil (S : List F) (d : ℕ) : uval S d [] = 0 := rfl

theorem uval_append (S : List F) (d : ℕ) (l1 l2 : List Entry) :
    uval S d (l1 ++ l2) = uval S d l1 + uval S d l2 := by
  simp [uval]

theorem uval_cons (S : List F) (d : ℕ) (e : Entry) (l : List Entry) :
    uval S d (e :: l) = (if e.origin = d ∧ e.leaf ∉ S then e.value.val else 0) + uval S d l := by
  rw [uval, List.map_cons, List.sum_cons]; rfl

theorem uval_congr (S S' : List F) (d : ℕ) (l : List Entry)
    (h : ∀ e ∈ l, (e.leaf ∈ S ↔ e.leaf ∈ S')) : uval S d l = uval S' d l := by
  unfold uval; congr 1; apply List.map_congr_left; intro e he; simp only [h e he]

theorem uval_zero (S : List F) (d : ℕ) (l : List Entry) (h : ∀ e ∈ l, e.origin ≠ d) :
    uval S d l = 0 := by
  unfold uval; apply List.sum_eq_zero; intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; simp [h e he]

theorem charged_snoc {b b' : Book Addr} {ch : ℕ × PoolStep Addr}
    (h : b'.charges = b.charges ++ [ch]) (d : ℕ) :
    b'.charged d = b.charged d + if ch.1 = d then ch.2.paid else 0 := by
  unfold Book.charged; rw [h, List.filter_append, List.map_append, List.sum_append]
  congr 1; by_cases hc : ch.1 = d <;> simp [hc]

theorem charged_congr {b b' : Book Addr} (h : b'.charges = b.charges) (d : ℕ) :
    b'.charged d = b.charged d := by
  unfold Book.charged; rw [h]

theorem charged_zero {b : Book Addr} {d : ℕ} (h : ∀ c ∈ b.charges, c.1 ≠ d) : b.charged d = 0 := by
  unfold Book.charged
  rw [List.filter_eq_nil_iff.2 (fun a ha => by simpa using h a ha)]; rfl

theorem depositValue_congr {b b' : Book Addr} (h : b'.deposits = b.deposits) (d : ℕ) :
    b'.depositValue d = b.depositValue d := by
  unfold Book.depositValue; rw [h]

theorem spentLeaves_congr {b b' : Book Addr} (h : b'.charges = b.charges) :
    spentLeaves H b' = spentLeaves H b := by
  unfold spentLeaves; rw [h]

theorem spentLeaves_snoc {b b' : Book Addr} {ch : ℕ × PoolStep Addr} {c v l n s : F}
    (h : b'.charges = b.charges ++ [ch]) (hs : ch.2.spendOf H = some (c, v, l, n, s)) :
    spentLeaves H b' = spentLeaves H b ++ [c] := by
  unfold spentLeaves; rw [h, List.filterMap_append]; simp [hs]

theorem getElem?_append_some {α : Type} {l l' : List α} {i : ℕ} {x : α} (h : l[i]? = some x) :
    (l ++ l')[i]? = some x := by
  have : i < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [List.getElem?_append_left this]; exact h

theorem getElem?_snoc_ne {α : Type} (l : List α) (y : α) {i : ℕ} (h : i ≠ l.length) :
    (l ++ [y])[i]? = l[i]? := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem lt_of_getElem?_some {α : Type} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) :
    i < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h

theorem nodup_split {l1 l2 : List Entry} {e : Entry}
    (h : ((l1 ++ e :: l2).map Entry.leaf).Nodup) :
    (∀ x ∈ l1, x.leaf ≠ e.leaf) ∧ (∀ x ∈ l2, x.leaf ≠ e.leaf) := by
  rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons] at h
  exact ⟨fun x hx hxe => h.1 (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, hxe⟩)),
    fun x hx hxe => h.1 (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, hxe⟩))⟩

/-! ## Break and LabelRepeat persist -/

theorem break_snoc {labelOf : ℕ → F} {tr : List (PoolStep Addr)} (st : PoolStep Addr)
    (h : Break H labelOf tr) : Break H labelOf (tr ++ [st]) := by
  rcases h with ⟨tr1, tr2, pub, so, co, asp, ver, w, rfl, rest⟩ | ⟨tr1, st1, tr2, rfl, rest⟩ |
    ⟨tr1, st1, tr2, st2, tr3, rfl, rest⟩
  · exact Or.inl ⟨tr1, tr2 ++ [st], pub, so, co, asp, ver, w, by simp, rest⟩
  · exact Or.inr (Or.inl ⟨tr1, st1, tr2 ++ [st], by simp, rest⟩)
  · exact Or.inr (Or.inr ⟨tr1, st1, tr2, st2, tr3 ++ [st], by simp, rest⟩)

theorem deposits_step (labelOf : ℕ → F) (b : Book Addr) (st : PoolStep Addr) :
    ∃ ys, (Book.step H labelOf b st).deposits = b.deposits ++ ys := by
  cases st with
  | deposit d v p => exact ⟨_, rfl⟩
  | withdraw pub so co asp ver w => exact ⟨[], (List.append_nil _).symm⟩
  | ragequit pub snd ver w => exact ⟨[], (List.append_nil _).symm⟩

theorem labelRepeat_snoc {labelOf : ℕ → F} {tr : List (PoolStep Addr)} (st : PoolStep Addr)
    (h : LabelRepeat H labelOf tr) : LabelRepeat H labelOf (tr ++ [st]) := by
  obtain ⟨i, j, hij, hj, hl⟩ := h
  obtain ⟨ys, hys⟩ := deposits_step (H := H) labelOf (book H labelOf tr) st
  refine ⟨i, j, hij, ?_, hl⟩
  rw [book_snoc, hys, List.length_append]; omega

/-! ## The invariant -/

/-- The accounting invariant of a trace prefix. -/
structure Acc (H : Hashes) (labelOf : ℕ → F) (tr : List (PoolStep Addr)) : Prop where
  entry : ∀ e ∈ (book H labelOf tr).ledger, H.h3 e.value e.label e.pre = e.leaf ∧
    ∃ x, (book H labelOf tr).deposits[e.origin]? = some x ∧ x.2.2 = e.label
  charge : ∀ ch ∈ (book H labelOf tr).charges, ch.2 ∈ tr ∧
    ch.1 < (book H labelOf tr).deposits.length ∧
    ∃ c v l n s, ch.2.spendOf H = some (c, v, l, n, s) ∧ c ∈ ledgerLeaves H labelOf tr ∧
      H.h3 v l (H.h2 n s) = c ∧ ch.2.spentHash = some (H.h1 n)
  acct : ∀ d, (book H labelOf tr).charged d +
    uval (spentLeaves H (book H labelOf tr)) d (book H labelOf tr).ledger =
      (book H labelOf tr).depositValue d
  wattr : ∀ d pub so co asp ver w,
    (d, PoolStep.withdraw pub so co asp ver w) ∈ (book H labelOf tr).charges →
      pub 5 = asp ∧ ∃ x ∈ (book H labelOf tr).deposits[d]?, climb H.h2 x.2.2 w.aspPath = pub 5
  rattr : LabelRepeat H labelOf tr ∨
    ∀ d pub sender ver w, (d, PoolStep.ragequit pub sender ver w) ∈ (book H labelOf tr).charges →
      ∃ x ∈ (book H labelOf tr).deposits[d]?, x.1 = sender

theorem spent_sub {labelOf : ℕ → F} {tr : List (PoolStep Addr)} (hA : Acc H labelOf tr) {c : F}
    (hc : c ∈ spentLeaves H (book H labelOf tr)) : c ∈ ledgerLeaves H labelOf tr := by
  obtain ⟨ch, hch, hc⟩ := List.mem_filterMap.1 hc
  obtain ⟨-, -, c0, v0, l0, n0, s0, hsp0, hc0, -⟩ := hA.charge ch hch
  rw [hsp0] at hc; simp only [Option.map_some, Option.some.injEq] at hc; rw [← hc]; exact hc0

theorem acc_nil (labelOf : ℕ → F) : Acc (Addr := Addr) H labelOf [] where
  entry := by simp [book]
  charge := by simp [book]
  acct := by intro d; simp [book, Book.charged, uval, Book.depositValue]
  wattr := by simp [book]
  rattr := Or.inr (by simp [book])

/-! ## A spend: the spent leaf is a recorded, unspent leaf with the witness's opening -/

theorem spend_core {labelOf : ℕ → F} {tr : List (PoolStep Addr)} {s : PoolState Addr}
    {pin pout : ℕ} (hinv : RunInv H labelOf tr s pin pout) (hA : Acc H labelOf tr)
    (st : PoolStep Addr) {c v l n sec : F} (hsp : st.spendOf H = some (c, v, l, n, sec))
    (hc : c ∈ ledgerLeaves H labelOf tr) (hh : H.h3 v l (H.h2 n sec) = c)
    (hnf : H.h1 n ∉ s.spent) :
    Break H labelOf (tr ++ [st]) ∨ ∃ e l1 l2, (book H labelOf tr).ledger = l1 ++ e :: l2 ∧
      e.leaf = c ∧ originOf (book H labelOf tr).ledger c = e.origin ∧ e.value = v ∧
      e.label = l ∧ e.pre = H.h2 n sec ∧ c ∉ spentLeaves H (book H labelOf tr) := by
  obtain ⟨e0, he0L, he0c⟩ := List.mem_map.1 hc
  obtain ⟨e, hf⟩ : ∃ e, (book H labelOf tr).ledger.find? (fun e => decide (e.leaf = c)) = some e := by
    cases hf : (book H labelOf tr).ledger.find? (fun e => decide (e.leaf = c)) with
    | none => exact absurd (List.find?_eq_none.1 hf e0 he0L) (by simp [he0c])
    | some e => exact ⟨e, rfl⟩
  have heL := List.mem_of_find?_eq_some hf
  have hec : e.leaf = c := by simpa using List.find?_some hf
  have horig : originOf (book H labelOf tr).ledger c = e.origin := by simp [originOf, hf]
  obtain ⟨hh', -⟩ := hA.entry e heL
  by_cases heq : (v, l, H.h2 n sec) = (e.value, e.label, e.pre)
  swap
  · refine Or.inl (Or.inr (Or.inl ⟨tr, st, [], rfl, c, v, l, n, sec, hsp, e, heL, hec, heq, ?_⟩))
    rw [hh', hec]; exact hh
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hv, hl, hp⟩ := heq
  by_cases hcs : c ∈ spentLeaves H (book H labelOf tr)
  · obtain ⟨ch, hch, hchc⟩ := List.mem_filterMap.1 hcs
    obtain ⟨hchtr, -, c0, v0, l0, n0, s0, hsp0, -, hh0, hsh0⟩ := hA.charge ch hch
    rw [hsp0] at hchc; simp only [Option.map_some, Option.some.injEq] at hchc
    subst hchc
    have hn0 : H.h1 n0 ∈ s.spent := (hinv.spent _).2 ⟨ch, hch, hsh0⟩
    have hne : n0 ≠ n := by rintro rfl; exact hnf hn0
    obtain ⟨t1, t2, ht⟩ := List.append_of_mem hchtr
    refine Or.inl (Or.inr (Or.inr ⟨t1, ch.2, t2, st, [], by simp [ht],
      c0, v0, l0, n0, s0, v, l, n, sec, hsp0, hsp, ?_⟩))
    by_cases hpp : H.h2 n0 s0 = H.h2 n sec
    · exact Or.inr ⟨by simp [hne], hpp⟩
    · exact Or.inl ⟨by simp [hpp], by rw [hh0, hh]⟩
  · obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem heL
    exact Or.inr ⟨e, l1, l2, hsplit, hec, horig, hv.symm, hl.symm, hp.symm, hcs⟩

/-! ## The three kinds of call -/

theorem acc_deposit {labelOf : ℕ → F} {tr : List (PoolStep Addr)}
    {s s' : PoolState Addr} {pin pout i o : ℕ} {dep : Addr} {v p : ℕ}
    (hrun : Run H labelOf tr s pin pout)
    (hex : PoolStep.exec H labelOf s (.deposit dep v p) = some (s', i, o))
    (hA : Acc H labelOf tr) : Acc H labelOf (tr ++ [.deposit dep v p]) := by
  obtain ⟨-, hv, -, -⟩ := exec_deposit_some H hex
  have hinv' := runInv H (Run.snoc hrun hex)
  obtain ⟨k, hk⟩ : ∃ k, (book H labelOf tr).deposits.length = k := ⟨_, rfl⟩
  have hdep : (book H labelOf (tr ++ [.deposit dep v p])).deposits =
      (book H labelOf tr).deposits ++ [(dep, v, labelOf (k + 1))] := by
    rw [book_snoc, ← hk]; rfl
  have hled : (book H labelOf (tr ++ [.deposit dep v p])).ledger =
      (book H labelOf tr).ledger ++ [⟨H.h3 (v : F) (labelOf (k + 1)) (p : F), (v : F),
        labelOf (k + 1), (p : F), k⟩] := by
    rw [book_snoc, ← hk]; rfl
  have hch : (book H labelOf (tr ++ [.deposit dep v p])).charges =
      (book H labelOf tr).charges := by
    rw [book_snoc]; rfl
  have hLnew : ledgerLeaves H labelOf (tr ++ [.deposit dep v p]) =
      ledgerLeaves H labelOf tr ++ [H.h3 (v : F) (labelOf (k + 1)) (p : F)] := by
    unfold ledgerLeaves; rw [hled, List.map_append]; rfl
  have hfresh : H.h3 (v : F) (labelOf (k + 1)) (p : F) ∉ ledgerLeaves H labelOf tr := by
    have hnd := hinv'.nodup
    rw [hLnew, List.nodup_append_comm, List.singleton_append, List.nodup_cons] at hnd
    exact hnd.1
  have hfreshS : H.h3 (v : F) (labelOf (k + 1)) (p : F) ∉ spentLeaves H (book H labelOf tr) :=
    fun h => hfresh (spent_sub hA h)
  have hvF : ((v : F)).val = v := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (lt_trans hv (by unfold SNARK_SCALAR_FIELD; norm_num))
  have hget : ((book H labelOf tr).deposits ++ [(dep, v, labelOf (k + 1))])[k]? =
      some (dep, v, labelOf (k + 1)) := by
    rw [← hk]; simp
  refine { entry := ?_, charge := ?_, acct := ?_, wattr := ?_, rattr := ?_ }
  · intro e he
    rw [hled, List.mem_append, List.mem_singleton] at he
    rw [hdep]
    rcases he with he | rfl
    · obtain ⟨h1, x, hx, hxl⟩ := hA.entry e he
      exact ⟨h1, x, getElem?_append_some hx, hxl⟩
    · exact ⟨rfl, _, hget, rfl⟩
  · intro ch hch'
    rw [hch] at hch'
    rw [hdep, hLnew]
    obtain ⟨h1, h2, c, v', l, n, sec, hsp, hcL, rest⟩ := hA.charge ch hch'
    refine ⟨List.mem_append_left _ h1, ?_, c, v', l, n, sec, hsp, List.mem_append_left _ hcL,
      rest⟩
    simp only [List.length_append, List.length_singleton]; omega
  · intro d
    have hold := hA.acct d
    rw [charged_congr hch, spentLeaves_congr hch, hled, uval_append, uval_cons, uval_nil]
    have hdv : (book H labelOf (tr ++ [.deposit dep v p])).depositValue d =
        ((((book H labelOf tr).deposits ++ [(dep, v, labelOf (k + 1))])[d]?).map
          (fun x => x.2.1)).getD 0 := by
      unfold Book.depositValue; rw [hdep]
    rw [hdv]
    by_cases hdk : d = k
    · rw [hdk]
      have hc0 : (book H labelOf tr).charged k = 0 :=
        charged_zero (fun c hc => by have := (hA.charge c hc).2.1; omega)
      have hu0 : uval (spentLeaves H (book H labelOf tr)) k (book H labelOf tr).ledger = 0 :=
        uval_zero _ _ _ (fun e he => by
          obtain ⟨-, x, hx, -⟩ := hA.entry e he
          have := lt_of_getElem?_some hx; omega)
      rw [hc0, hu0, hget]
      simp [hfreshS, hvF]
    · rw [getElem?_snoc_ne _ _ (by omega : d ≠ (book H labelOf tr).deposits.length)]
      unfold Book.depositValue at hold
      have hkd : k ≠ d := fun h => hdk h.symm
      simpa [hkd] using hold
  · intro d pub so co asp ver w hmem
    rw [hch] at hmem
    rw [hdep]
    obtain ⟨hasp, x, hx, hc⟩ := hA.wattr _ _ _ _ _ _ _ hmem
    exact ⟨hasp, x, getElem?_append_some hx, hc⟩
  · rcases hA.rattr with hL | hR
    · exact Or.inl (labelRepeat_snoc _ hL)
    · refine Or.inr fun d pub sender ver w hmem => ?_
      rw [hch] at hmem
      rw [hdep]
      obtain ⟨x, hx, hc⟩ := hR _ _ _ _ _ hmem
      exact ⟨x, getElem?_append_some hx, hc⟩

theorem acc_withdraw {WAccepts : WithdrawPublic → WithdrawWitness → Prop}
    (hW : WithdrawSound H WAccepts) {labelOf : ℕ → F} {tr : List (PoolStep Addr)}
    {s s' : PoolState Addr} {pin pout i o : ℕ} {pub : Fin 8 → F} {so co : Prop} {asp : F}
    {ver : Prop} {w : WithdrawWitness}
    (hrun : Run H labelOf tr s pin pout)
    (hex : PoolStep.exec H labelOf s (.withdraw pub so co asp ver w) = some (s', i, o))
    (hacc : ver → WAccepts (WithdrawPublic.ofSignals pub) w) (hA : Acc H labelOf tr) :
    Break H labelOf (tr ++ [.withdraw pub so co asp ver w]) ∨
      Acc H labelOf (tr ++ [.withdraw pub so co asp ver w]) := by
  have hinv := runInv H hrun
  obtain ⟨-, -, hknown, hasp5, hver, hnf, -, hfresh, -, -⟩ := exec_withdraw_some H hex
  have hwa := hacc hver
  have h1 : climb H.h2 (w.spent H) w.statePath = pub 3 := hW.w1 _ _ hwa
  have h2 : climb H.h2 w.label w.aspPath = pub 5 := hW.w2 _ _ hwa
  have h3 : pub 1 = H.h1 w.existingNullifier := hW.w3 _ _ hwa
  have h4 : (pub 2).val ≤ w.existingValue.val ∧ pub 0 = w.change H (pub 2) := hW.w4 _ _ hwa
  have hleaves : s.tree.leaves = ledgerLeaves H labelOf tr := by
    rw [hinv.tree, pushAll_leaves]
  obtain ⟨hr0, ri, -, hri⟩ := hknown
  rcases hinv.roots ri with h0 | ⟨k, hk0, hkL, hrk⟩
  · exact absurd (hri.symm.trans h0) hr0
  have hne : (ledgerLeaves H labelOf tr).take k ≠ [] := by
    intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · rw [h, List.length_nil] at hkL; omega
  have hroot : imtRoot H.h2 ((ledgerLeaves H labelOf tr).take k) = some (pub 3) := by
    rw [(treeAgree H _ hne).1, ← hrk, hri]
  rcases membershipSound H.h2 _ (w.spent H) (pub 3) w.statePath hroot h1 with hm | hpb
  swap
  · exact Or.inl (Or.inl ⟨tr, [], pub, so, co, asp, ver, w, rfl, _, List.take_prefix _ _,
      hroot, hpb⟩)
  have hcL : w.spent H ∈ ledgerLeaves H labelOf tr := List.mem_of_mem_take hm
  rcases spend_core hinv hA (.withdraw pub so co asp ver w) (c := w.spent H)
    (v := w.existingValue) (l := w.label) (n := w.existingNullifier) (sec := w.existingSecret)
    rfl hcL rfl (by rw [← h3]; exact hnf)
    with hb | ⟨e, l1, l2, hsplit, hec, horig, hev, hel, hep, hcs⟩
  · exact Or.inl hb
  right
  have heL : e ∈ (book H labelOf tr).ledger := by rw [hsplit]; simp
  obtain ⟨-, x, hx, hxl⟩ := hA.entry e heL
  have hdep : (book H labelOf (tr ++ [.withdraw pub so co asp ver w])).deposits =
      (book H labelOf tr).deposits := by rw [book_snoc]; rfl
  have hled : (book H labelOf (tr ++ [.withdraw pub so co asp ver w])).ledger =
      (book H labelOf tr).ledger ++ [⟨pub 0, w.existingValue - pub 2, w.label,
        precommitment H w.newNullifier w.newSecret, e.origin⟩] := by
    rw [book_snoc, ← horig]; rfl
  have hch : (book H labelOf (tr ++ [.withdraw pub so co asp ver w])).charges =
      (book H labelOf tr).charges ++ [(e.origin, .withdraw pub so co asp ver w)] := by
    rw [book_snoc, ← horig]; rfl
  have hLnew : ledgerLeaves H labelOf (tr ++ [.withdraw pub so co asp ver w]) =
      ledgerLeaves H labelOf tr ++ [pub 0] := by
    unfold ledgerLeaves; rw [hled, List.map_append]; rfl
  have hSnew : spentLeaves H (book H labelOf (tr ++ [.withdraw pub so co asp ver w])) =
      spentLeaves H (book H labelOf tr) ++ [w.spent H] :=
    spentLeaves_snoc (v := w.existingValue) (l := w.label) (n := w.existingNullifier)
      (s := w.existingSecret) hch rfl
  have hp0 : pub 0 ∉ ledgerLeaves H labelOf tr := by rw [← hleaves]; exact hfresh
  have hp0S : pub 0 ∉ spentLeaves H (book H labelOf tr) := fun h => hp0 (spent_sub hA h)
  have hp0c : pub 0 ≠ w.spent H := fun h => hp0 (h ▸ hcL)
  refine { entry := ?_, charge := ?_, acct := ?_, wattr := ?_, rattr := ?_ }
  · intro e' he'
    rw [hled, List.mem_append, List.mem_singleton] at he'
    rw [hdep]
    rcases he' with he' | rfl
    · exact hA.entry e' he'
    · exact ⟨h4.2.symm, x, hx, hxl.trans hel⟩
  · intro ch hch'
    rw [hch, List.mem_append, List.mem_singleton] at hch'
    rw [hdep, hLnew]
    rcases hch' with hch' | rfl
    · obtain ⟨h1', h2', c, v, l, n, sec, hsp, hcL', rest⟩ := hA.charge ch hch'
      exact ⟨List.mem_append_left _ h1', h2', c, v, l, n, sec, hsp,
        List.mem_append_left _ hcL', rest⟩
    · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), lt_of_getElem?_some hx,
        w.spent H, w.existingValue, w.label, w.existingNullifier, w.existingSecret, rfl,
        List.mem_append_left _ hcL, rfl, congrArg some h3⟩
  · intro d
    have hold := hA.acct d
    rw [charged_snoc hch, depositValue_congr hdep, hSnew, hled, hsplit]
    rw [hsplit] at hold
    have hnd := hinv.nodup
    unfold ledgerLeaves at hnd
    rw [hsplit] at hnd
    obtain ⟨hn1, hn2⟩ := nodup_split hnd
    simp only [uval_append, uval_cons, uval_nil] at hold ⊢
    rw [uval_congr _ (spentLeaves H (book H labelOf tr)) d l1 (fun y hy => by
          have := hn1 y hy; rw [hec] at this; simp [this]),
        uval_congr _ (spentLeaves H (book H labelOf tr)) d l2 (fun y hy => by
          have := hn2 y hy; rw [hec] at this; simp [this])]
    have hchg := change_exact w.existingValue (pub 2) h4.1
    by_cases hd : e.origin = d
    · subst hd
      simp [hec, hcs, hev, hp0S, hp0c, PoolStep.paid] at hold ⊢
      omega
    · simp [hd] at hold ⊢
      omega
  · intro d pub' so' co' asp' ver' w' hmem
    rw [hch, List.mem_append, List.mem_singleton] at hmem
    rw [hdep]
    rcases hmem with hmem | hmem
    · exact hA.wattr _ _ _ _ _ _ _ hmem
    · simp only [Prod.mk.injEq, PoolStep.withdraw.injEq] at hmem
      obtain ⟨rfl, rfl, -, -, rfl, -, rfl⟩ := hmem
      exact ⟨hasp5, x, hx, by rw [hxl, hel]; exact h2⟩
  · rcases hA.rattr with hL | hR
    · exact Or.inl (labelRepeat_snoc _ hL)
    · refine Or.inr fun d pub' snd ver' w' hmem => ?_
      rw [hch, List.mem_append, List.mem_singleton] at hmem
      rw [hdep]
      rcases hmem with hmem | hmem
      · exact hR _ _ _ _ _ hmem
      · simp at hmem

theorem acc_ragequit {CAccepts : CommitmentPublic → CommitmentWitness → Prop}
    (hC : CommitmentSound H CAccepts) {labelOf : ℕ → F} {tr : List (PoolStep Addr)}
    {s s' : PoolState Addr} {pin pout i o : ℕ} {pub : Fin 4 → F} {sender : Addr}
    {ver : Prop} {w : CommitmentWitness}
    (hrun : Run H labelOf tr s pin pout)
    (hex : PoolStep.exec H labelOf s (.ragequit pub sender ver w) = some (s', i, o))
    (hacc : ver → CAccepts (CommitmentPublic.ofSignals pub) w) (hA : Acc H labelOf tr) :
    Break H labelOf (tr ++ [.ragequit pub sender ver w]) ∨
      Acc H labelOf (tr ++ [.ragequit pub sender ver w]) := by
  have hinv := runInv H hrun
  obtain ⟨hdepo, hver, hin, hnf, -, -⟩ := exec_ragequit_some H hex
  have hca := hacc hver
  have c1 : pub 0 = H.h3 (pub 2) (pub 3) (H.h2 w.nullifier w.secret) := hC.c1 _ _ hca
  have c2 : pub 1 = H.h1 w.nullifier := hC.c2 _ _ hca
  have hcL : pub 0 ∈ ledgerLeaves H labelOf tr := by
    rw [← pushAll_leaves H (ledgerLeaves H labelOf tr), ← hinv.tree]; exact hin
  rcases spend_core hinv hA (.ragequit pub sender ver w) (c := pub 0) (v := pub 2) (l := pub 3)
    (n := w.nullifier) (sec := w.secret) rfl hcL c1.symm (by rw [← c2]; exact hnf)
    with hb | ⟨e, l1, l2, hsplit, hec, horig, hev, hel, hep, hcs⟩
  · exact Or.inl hb
  right
  have heL : e ∈ (book H labelOf tr).ledger := by rw [hsplit]; simp
  obtain ⟨-, x, hx, hxl⟩ := hA.entry e heL
  have hdep : (book H labelOf (tr ++ [.ragequit pub sender ver w])).deposits =
      (book H labelOf tr).deposits := by rw [book_snoc]; rfl
  have hled : (book H labelOf (tr ++ [.ragequit pub sender ver w])).ledger =
      (book H labelOf tr).ledger := by rw [book_snoc]; rfl
  have hch : (book H labelOf (tr ++ [.ragequit pub sender ver w])).charges =
      (book H labelOf tr).charges ++ [(e.origin, .ragequit pub sender ver w)] := by
    rw [book_snoc, ← horig]; rfl
  have hLnew : ledgerLeaves H labelOf (tr ++ [.ragequit pub sender ver w]) =
      ledgerLeaves H labelOf tr := by unfold ledgerLeaves; rw [hled]
  have hSnew : spentLeaves H (book H labelOf (tr ++ [.ragequit pub sender ver w])) =
      spentLeaves H (book H labelOf tr) ++ [pub 0] :=
    spentLeaves_snoc (v := pub 2) (l := pub 3) (n := w.nullifier) (s := w.secret) hch rfl
  refine { entry := ?_, charge := ?_, acct := ?_, wattr := ?_, rattr := ?_ }
  · intro e' he'
    rw [hled] at he'
    rw [hdep]
    exact hA.entry e' he'
  · intro ch hch'
    rw [hch, List.mem_append, List.mem_singleton] at hch'
    rw [hdep, hLnew]
    rcases hch' with hch' | rfl
    · obtain ⟨h1', rest⟩ := hA.charge ch hch'
      exact ⟨List.mem_append_left _ h1', rest⟩
    · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), lt_of_getElem?_some hx,
        pub 0, pub 2, pub 3, w.nullifier, w.secret, rfl, hcL, c1.symm, congrArg some c2⟩
  · intro d
    have hold := hA.acct d
    rw [charged_snoc hch, depositValue_congr hdep, hSnew, hled, hsplit]
    rw [hsplit] at hold
    have hnd := hinv.nodup
    unfold ledgerLeaves at hnd
    rw [hsplit] at hnd
    obtain ⟨hn1, hn2⟩ := nodup_split hnd
    simp only [uval_append, uval_cons] at hold ⊢
    rw [uval_congr _ (spentLeaves H (book H labelOf tr)) d l1 (fun y hy => by
          have := hn1 y hy; rw [hec] at this; simp [this]),
        uval_congr _ (spentLeaves H (book H labelOf tr)) d l2 (fun y hy => by
          have := hn2 y hy; rw [hec] at this; simp [this])]
    by_cases hd : e.origin = d
    · subst hd
      simp [hec, hcs, hev, PoolStep.paid] at hold ⊢
      omega
    · simp [hd] at hold ⊢
      omega
  · intro d pub' so' co' asp' ver' w' hmem
    rw [hch, List.mem_append, List.mem_singleton] at hmem
    rw [hdep]
    rcases hmem with hmem | hmem
    · exact hA.wattr _ _ _ _ _ _ _ hmem
    · simp at hmem
  · rcases hA.rattr with hL | hR
    · exact Or.inl (labelRepeat_snoc _ hL)
    obtain ⟨j, y, hy, hy1, hy2⟩ := hinv.depositors _ _ hdepo
    by_cases hjo : j = e.origin
    · subst hjo
      refine Or.inr fun d pub' snd ver' w' hmem => ?_
      rw [hch, List.mem_append, List.mem_singleton] at hmem
      rw [hdep]
      rcases hmem with hmem | hmem
      · exact hR _ _ _ _ _ hmem
      · simp only [Prod.mk.injEq, PoolStep.ragequit.injEq] at hmem
        obtain ⟨rfl, -, rfl, -, -⟩ := hmem
        exact ⟨y, hy, hy1⟩
    · left
      have hlx := hinv.depLabel _ _ hx
      have hly := hinv.depLabel _ _ hy
      have heqlab : labelOf (j + 1) = labelOf (e.origin + 1) := by
        rw [← hlx, ← hly, hy2, hxl, hel]
      have hj := lt_of_getElem?_some hy
      have ho := lt_of_getElem?_some hx
      rcases Nat.lt_or_gt_of_ne hjo with h | h
      · exact ⟨j, e.origin, h, by rw [hdep]; exact ho, heqlab⟩
      · exact ⟨e.origin, j, h, by rw [hdep]; exact hj, heqlab.symm⟩

/-! ## Every run: a break, or the invariant -/

theorem acc_run {WAccepts : WithdrawPublic → WithdrawWitness → Prop}
    {CAccepts : CommitmentPublic → CommitmentWitness → Prop}
    (hW : WithdrawSound H WAccepts) (hC : CommitmentSound H CAccepts) {labelOf : ℕ → F}
    {tr : List (PoolStep Addr)} {s : PoolState Addr} {pin pout : ℕ}
    (hrun : Run H labelOf tr s pin pout) (hacc : TraceAccepted WAccepts CAccepts tr) :
    Break H labelOf tr ∨ Acc H labelOf tr := by
  induction hrun with
  | nil => exact Or.inr (acc_nil labelOf)
  | @snoc tr s s' pin pout i o st hrun hex ih =>
    have hacc1 : TraceAccepted WAccepts CAccepts tr :=
      fun x hx => hacc x (List.mem_append_left _ hx)
    have hst := hacc st (List.mem_append_right _ (List.mem_singleton_self _))
    rcases ih hacc1 with hb | hA
    · exact Or.inl (break_snoc st hb)
    cases st with
    | deposit dep v p => exact Or.inr (acc_deposit hrun hex hA)
    | withdraw pub so co asp ver w => exact acc_withdraw hW hrun hex hst hA
    | ragequit pub sender ver w => exact acc_ragequit hC hrun hex hst hA

/-! ## The two theorems -/

theorem conservation_perDeposit (H : Hashes)
    {WAccepts : WithdrawPublic → WithdrawWitness → Prop}
    {CAccepts : CommitmentPublic → CommitmentWitness → Prop}
    (hW : WithdrawSound H WAccepts) (hC : CommitmentSound H CAccepts) :
    ConservationPerDeposit (Addr := Addr) H WAccepts CAccepts := by
  intro labelOf tr s pin pout hrun hacc
  rcases acc_run hW hC hrun hacc with hb | hA
  · exact Or.inl hb
  · right
    dsimp only
    refine ⟨fun c hc => (hA.charge c hc).2.1, fun d => ?_, hA.wattr, hA.rattr⟩
    have := hA.acct d
    omega

theorem sum_charged (n : ℕ) : ∀ (cs : List (ℕ × PoolStep Addr)), (∀ c ∈ cs, c.1 < n) →
    (cs.map (fun c => c.2.paid)).sum =
      ∑ d ∈ Finset.range n, ((cs.filter (fun c => decide (c.1 = d))).map (fun c => c.2.paid)).sum
  | [], _ => by simp
  | c :: cs, h => by
    rw [List.map_cons, List.sum_cons, sum_charged n cs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hc : c.1 < n := h c List.mem_cons_self
    have : ∀ d, (((c :: cs).filter (fun c => decide (c.1 = d))).map (fun c => c.2.paid)).sum =
        (if c.1 = d then c.2.paid else 0) +
          ((cs.filter (fun c => decide (c.1 = d))).map (fun c => c.2.paid)).sum := by
      intro d; by_cases hd : c.1 = d <;> simp [hd]
    rw [Finset.sum_congr rfl (fun d _ => this d), Finset.sum_add_distrib]
    simp [hc]

theorem sum_depositValue : ∀ (l : List (Addr × ℕ × F)),
    ∑ d ∈ Finset.range l.length, ((l[d]?).map (fun x => x.2.1)).getD 0 =
      (l.map (fun x => x.2.1)).sum
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    rw [sum_depositValue l]; omega

theorem conservation_global (H : Hashes)
    {WAccepts : WithdrawPublic → WithdrawWitness → Prop}
    {CAccepts : CommitmentPublic → CommitmentWitness → Prop}
    (hW : WithdrawSound H WAccepts) (hC : CommitmentSound H CAccepts) :
    ConservationGlobal (Addr := Addr) H WAccepts CAccepts := by
  intro labelOf tr s pin pout hrun hacc
  rcases conservation_perDeposit H hW hC labelOf tr s pin pout hrun hacc with hb | hP
  · exact Or.inr hb
  left
  dsimp only at hP
  obtain ⟨hlt, hle, -, -⟩ := hP
  have hinv := runInv H hrun
  rw [hinv.pin, hinv.pout, ← sum_depositValue, sum_charged _ _ hlt]
  exact Finset.sum_le_sum (fun d _ => hle d)

#print axioms conservation_perDeposit
#print axioms conservation_global

end PPStatement
