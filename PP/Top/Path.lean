import PP.Main

/-!
# The path function and the template's root

`climb_pathOf`: climbing the steps that `PP.Main.pathOf` reads off a tree's siblings and index
gives the root that `PP.MerkleTree.rootSpec` computes. `inputs_of_path`: every path of at most 32
steps with non-zero siblings is `pathOf` of some 32 siblings and an index below `2^32`.
`honest_inputs`: the honest user's inputs for one tree (the bridge for W7 and D2).
-/

namespace PP.Top.Path

open PPStatement (Step climb imtRoot imtDepth NoZeroNode MAX_TREE_DEPTH)
open PP.Main (H pathOf)
open Specs.Poseidon (BN254_PRIME)

abbrev F := PP.Main.F

/-- Climbing the filtered steps of `n` levels is the fold of the level function over the levels
(generic in the field, so that no coercion between the two spellings of `F` is involved). -/
theorem climb_gen {α : Type} [Zero α] [DecidableEq α] (h : α → α → α) :
    ∀ (n : ℕ) (s b : Fin n → α) (x : α),
    climb h x ((List.finRange n).filterMap fun i : Fin n =>
        if s i = 0 then none else some (⟨s i, decide (b i = 0)⟩ : Step α)) =
      Fin.foldl n (fun node i =>
        if s i = 0 then node else if b i = 0 then h node (s i) else h (s i) node) x
  | 0, s, b, x => by simp [climb]
  | n+1, s, b, x => by
    rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map,
      PPStatement.climb_append, Fin.foldl_succ_last]
    simp only [Function.comp_def]
    rw [climb_gen h n (fun i => s i.castSucc) (fun i => b i.castSucc) x]
    by_cases ha : s (Fin.last n) = 0
    · simp [ha, climb]
    · by_cases hc : b (Fin.last n) = 0
      · simp [ha, hc, climb, PPStatement.Step.pair]
      · simp [ha, hc, climb, PPStatement.Step.pair]

/-- `pathOf` on a vector of siblings, level by level. -/
theorem pathOf_vec {d : ℕ} (sib : Vector F d) (idx dep : F) :
    pathOf ⟨sib.toList, idx, dep⟩ = (List.finRange d).filterMap fun i : Fin d =>
      if sib[i] = 0 then none
      else some (⟨sib[i], decide ((Utils.Bits.fieldToBits d idx)[i] = 0)⟩ : Step F) := by
  obtain ⟨⟨l⟩, rfl⟩ := sib
  rfl

/-- 1. Climbing `pathOf` gives the template's root. -/
theorem climb_pathOf {d : ℕ} (sib : Vector F d) (idx dep leaf : F) :
    climb H.h2 leaf (pathOf ⟨sib.toList, idx, dep⟩) =
      PP.MerkleTree.rootSpec leaf sib (Utils.Bits.fieldToBits d idx) := by
  rw [pathOf_vec]
  unfold PP.MerkleTree.rootSpec PP.MerkleTree.levelSpec
  exact climb_gen (α := F) H.h2 d (fun i => sib[i])
    (fun i => (Utils.Bits.fieldToBits d idx)[i]) leaf

theorem filterMap_finRange_getElem? {β : Type _} : ∀ (n : ℕ) (p : List β), p.length ≤ n →
    (List.finRange n).filterMap (fun i => p[i.val]?) = p
  | 0, p, h => by
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp
  | n+1, [], _ => by simp
  | n+1, a :: p, h => by
    rw [List.finRange_succ, List.filterMap_cons]
    simp only [Fin.val_zero, List.getElem?_cons_zero, List.filterMap_map, Function.comp_def,
      Fin.val_succ, List.getElem?_cons_succ]
    rw [filterMap_finRange_getElem? n p (by simp at h; omega)]

theorem step_eta {α : Type} (st : Step α) : (⟨st.sibling, st.isLeft⟩ : Step α) = st := rfl

/-- The filtered steps of level functions that encode a path are that path (generic). -/
theorem filterMap_eq_path {α : Type} [Zero α] [DecidableEq α] (p : List (Step α)) (n : ℕ)
    (hlen : p.length ≤ n) (hnz : ∀ st ∈ p, st.sibling ≠ 0) (s b : Fin n → α)
    (hs : ∀ i : Fin n, s i = if h : i.val < p.length then p[i.val].sibling else 0)
    (hb : ∀ (i : Fin n) (h : i.val < p.length), decide (b i = 0) = p[i.val].isLeft) :
    (List.finRange n).filterMap (fun i : Fin n =>
      if s i = 0 then none else some (⟨s i, decide (b i = 0)⟩ : Step α)) = p := by
  rw [List.filterMap_congr (g := fun i : Fin n => p[i.val]?) ?_]
  · exact filterMap_finRange_getElem? n p hlen
  intro i _
  by_cases h : i.val < p.length
  · have hne : p[i.val].sibling ≠ 0 := hnz _ (List.getElem_mem h)
    simp [hs i, h, hne, hb i h, step_eta]
  · simp [hs i, h]

/-- 2. Every path of at most 32 steps with non-zero siblings is `pathOf` of some inputs. -/
theorem inputs_of_path (p : List (Step PPStatement.F)) (hlen : p.length ≤ 32)
    (hnz : ∀ st ∈ p, st.sibling ≠ 0) :
    ∃ (sib : Vector F 32) (idx : F), idx.val < 2^32 ∧
      ∀ dep : F, pathOf ⟨sib.toList, idx, dep⟩ = p := by
  let sib : Vector F 32 :=
    Vector.ofFn fun i => if h : i.val < p.length then p[i.val].sibling else 0
  let bits : Vector F 32 := Vector.ofFn fun i =>
    if h : i.val < p.length then (if p[i.val].isLeft then 0 else 1) else 0
  have hbits : ∀ (i : ℕ) (hi : i < 32), bits[i] = 0 ∨ bits[i] = 1 := by
    intro i hi
    simp only [bits, Vector.getElem_ofFn]
    split_ifs <;> simp
  have h32 : 2^32 < BN254_PRIME := by
    have := PP.Main.Withdraw.two_pow_depth_lt
    unfold PP.Main.Withdraw.depth at this
    exact this
  have hidx := Utils.Bits.fieldFromBits_lt bits hbits
  have hround := Utils.Bits.fieldToBits_fieldFromBits h32 bits hbits
  refine ⟨sib, Utils.Bits.fieldFromBits bits, hidx, fun dep => ?_⟩
  rw [pathOf_vec, hround]
  have hs : ∀ i : Fin 32, sib[i] = if h : i.val < p.length then p[i.val].sibling else 0 := by
    intro i
    simp only [sib, Fin.getElem_fin, Vector.getElem_ofFn]
    rfl
  have hb : ∀ (i : Fin 32) (h : i.val < p.length), decide (bits[i] = 0) = p[i.val].isLeft := by
    intro i h
    simp only [bits, Fin.getElem_fin, Vector.getElem_ofFn, h, ↓reduceDIte]
    cases p[i.val].isLeft <;> simp
  exact filterMap_eq_path (α := F) p 32 hlen hnz (fun i => sib[i]) (fun i => bits[i]) hs hb

/-- 3. The honest user's inputs for one tree: a leaf of a LeanIMT of depth at most 32 with no
zero node has 32 siblings and an index below `2^32` on which the template's root is the tree's
root, and climbing `pathOf` of them reaches the root, whatever the depth signal. -/
theorem honest_inputs (L : List PPStatement.F) (x R : PPStatement.F)
    (hR : imtRoot H.h2 L = some R) (hx : x ∈ L) (hnz : NoZeroNode H.h2 L)
    (hd : imtDepth L.length ≤ MAX_TREE_DEPTH) :
    ∃ (sib : Vector F 32) (idx : F), idx.val < 2^32 ∧
      PP.MerkleTree.rootSpec x sib (Utils.Bits.fieldToBits 32 idx) = R ∧
      ∀ dep : F, climb H.h2 x (pathOf ⟨sib.toList, idx, dep⟩) = R := by
  obtain ⟨path, hclimb, hlen, -, hsib⟩ := PPStatement.honestPath_nonzero H.h2 L x R hR hx hnz
  obtain ⟨sib, idx, hidx, hp⟩ := inputs_of_path path (le_trans hlen hd) hsib
  refine ⟨sib, idx, hidx, ?_, fun dep => by rw [hp dep]; exact hclimb⟩
  rw [← climb_pathOf sib idx 0 x, hp 0]
  exact hclimb

end PP.Top.Path
