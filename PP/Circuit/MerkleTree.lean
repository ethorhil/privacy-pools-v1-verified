import Clean.Circomlib.Poseidon
import Clean.Circomlib.Bitify
import Clean.Circomlib.Comparators
import Clean.Circomlib.Mux1

/-!
# LeanIMTInclusionProof, copied from Privacy Pools v1

Source: `packages/circuits/circuits/merkleTree.circom` at `v1.3.0`
(`c312dcd58f6ad085204be61923c49f8065e4e9ae`, blob `f1bf4c341a`). Line-by-line map:
`docs/mirror-map.md`.

```
template LeanIMTInclusionProof(maxDepth) {
    signal input leaf;               // The leaf value to prove inclusion for
    signal input leafIndex;          // The index of the leaf in the tree
    signal input siblings[maxDepth]; // The sibling values along the path to the root
    signal input actualDepth;        // Current tree depth (unused as |siblings| <= actualDepth)

    signal output out;               // The computed root value

    signal nodes[maxDepth + 1];      // Array to store computed node values at each level
    signal indices[maxDepth];        // Array to store path indices for each level

    component siblingIsEmpty[maxDepth];      // Checks if sibling node is empty (zero)
    component hashInCorrectOrder[maxDepth];   // Orders node pairs for hashing
    component latestValidHash[maxDepth];      // Selects between hash and propagation
    component poseidons[maxDepth];

    // Check provided depth is valid according to the max depth
    component depthCheck = LessEqThan(6);
    depthCheck.in[0] <== actualDepth;
    depthCheck.in[1] <== maxDepth;
    depthCheck.out === 1;

    // Convert leaf index to binary path
    component indexToPath = Num2Bits(maxDepth);
    indexToPath.in <== leafIndex;
    indices <== indexToPath.out;

    // Initialize with leaf value
    nodes[0] <== leaf;

    // For each level up to maxDepth
    for (var i = 0; i < maxDepth; i++) {
        // Prepare node pairs for both possible orderings (left/right)
        var childrenToSort[2][2] = [ [nodes[i], siblings[i]], [siblings[i], nodes[i]] ];
        hashInCorrectOrder[i] = MultiMux1(2);
        hashInCorrectOrder[i].c <== childrenToSort;
        hashInCorrectOrder[i].s <== indices[i];

        // Hash the nodes
        poseidons[i] = Poseidon(2);
        poseidons[i].inputs <== hashInCorrectOrder[i].out;

        // Check if sibling is empty (zero)
        siblingIsEmpty[i] = IsZero();
        siblingIsEmpty[i].in <== siblings[i];

        // Either keep the previous hash (no more siblings) or the new one
        nodes[i + 1] <== (nodes[i] - poseidons[i].out) * siblingIsEmpty[i].out + poseidons[i].out;
    }

    // Output final computed root
    out <== nodes[maxDepth];
}
```

Conventions as in `PP/Circuit/Commitment.lean` (component inputs are expressions; a signal
assigned from another signal is that signal). `nodes[0] <== leaf`, `indices <== indexToPath.out`
and `out <== nodes[maxDepth]` are therefore aliases. `nodes[i + 1] <== ...` is a new witness with
its constraint (`<==` on an expression). The loop is `Circuit.foldlRange` over the levels, with the
current node as its state. `latestValidHash` is declared in the source and never used; it has no
counterpart. `maxDepth` enters `depthCheck.in[1]` as the constant `maxDepth`.
-/

namespace PP.MerkleTree

theorem foldl_const_eq_ite {α : Type} (n : ℕ) (init : α) (f : Fin n → α) :
    Fin.foldl n (fun _ i => f i) init =
      if h : n = 0 then init else f ⟨n - 1, by omega⟩ := by
  cases n <;> simp [Fin.foldl_const, Fin.last]


open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t3 poseidon)

instance : Fact (BN254_PRIME > 2) := ⟨by unfold BN254_PRIME BN254.scalarFieldSize; norm_num⟩

theorem two_pow_seven_lt : 2^(6+1) < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

structure Inputs (maxDepth : ℕ) (F : Type) where
  leaf : F
  leafIndex : F
  siblings : Vector F maxDepth
  actualDepth : F
deriving ProvableStruct

/-- One loop iteration, level `i`: `node` is `nodes[i]`, the result is `nodes[i + 1]`. -/
def level {maxDepth : ℕ} (siblings indices : Vector (Expression F) maxDepth)
    (node : Expression F) (i : Fin maxDepth) : Circuit F (Expression F) := do
  let hashInCorrectOrder ← Circomlib.MultiMux1.circuit 2
    { c := #v[(node, siblings[i]), (siblings[i], node)], s := indices[i] }
  let poseidon ← Circomlib.Poseidon.Poseidon2.circuit hashInCorrectOrder
  let siblingIsEmpty ← Circomlib.IsZero.circuit siblings[i]
  let next <== (node - poseidon) * siblingIsEmpty + poseidon
  return next

def main (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (Inputs maxDepth) F) :
    Circuit F (Expression F) := do
  -- Check provided depth is valid according to the max depth
  let depthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_seven_lt
    (input.actualDepth, .const (maxDepth : F))
  depthCheck === 1
  -- Convert leaf index to binary path
  let indices ← Circomlib.Num2Bits.circuit maxDepth hn input.leafIndex
  -- nodes[0] is leaf; for each level up to maxDepth
  let out ← Circuit.foldlRange maxDepth input.leaf (level input.siblings indices)
    ⟨501, by
      intro pair n
      simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
        Circomlib.Poseidon.circuit, Circomlib.IsZero.circuit]
      rfl⟩
  -- Output final computed root
  return out

/-! ## What the template computes

Written from the template's comments: a level with an empty (zero) sibling passes the node up
unchanged; otherwise the node is hashed with its sibling, the node on the left when the index bit
is 0. The path bits are the low `maxDepth` bits of `leafIndex`. The depth check only says
something when both sides of `LessEqThan(6)` are below `2^6`. -/

/-- One level, from the template's comments. -/
def levelSpec (node sibling bit : F) : F :=
  if sibling = 0 then node
  else if bit = 0 then poseidon params_t3 #v[node, sibling]
  else poseidon params_t3 #v[sibling, node]

/-- The root reached from `leaf` along `siblings`, with path bits `bits` (level 0 first). -/
def rootSpec {n : ℕ} (leaf : F) (siblings bits : Vector F n) : F :=
  Fin.foldl n (fun node i => levelSpec node siblings[i] bits[i]) leaf

def Spec (maxDepth : ℕ) (input : Inputs maxDepth F) (out : F) : Prop :=
  input.leafIndex.val < 2^maxDepth ∧
  out = rootSpec input.leaf input.siblings (Utils.Bits.fieldToBits maxDepth input.leafIndex) ∧
  (maxDepth < 2^6 → input.actualDepth.val < 2^6 → input.actualDepth.val ≤ maxDepth)

/-- What an honest prover supplies. `maxDepth < 2^6` is a condition on the parameter (32 in
`Withdraw`), needed by `LessEqThan(6)`. -/
-- `hn` in `main`, `soundness` and `completeness` is the parameter condition `2^maxDepth < p`.
def ProverAssumptions (maxDepth : ℕ) (input : Inputs maxDepth F) : Prop :=
  input.leafIndex.val < 2^maxDepth ∧ input.actualDepth.val ≤ maxDepth ∧ maxDepth < 2^6

instance elaborated (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    ElaboratedCircuit F (Inputs maxDepth) field (main maxDepth hn) := by
  elaborate_circuit



theorem level_output (m k : ℕ) (s ind : Vector (Expression F) m) (node : Expression F) (i : Fin m) :
    (level s ind node i).output k = var ⟨k + 500⟩ := by
  simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
        Circomlib.Poseidon.circuit, Circomlib.IsZero.circuit, show params_t3.nPartial = 57 from rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc, show 0 < 57 from by norm_num, ite_true]

theorem level_localLength (m k : ℕ) (s ind : Vector (Expression F) m) (node : Expression F) (i : Fin m) :
    Operations.localLength (level s ind node i k).2 = 501 := by
  show (level s ind node i).localLength k = 501
  simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
        Circomlib.Poseidon.circuit, Circomlib.IsZero.circuit, show params_t3.nPartial = 57 from rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd, show 0 < 57 from by norm_num, ite_true]

theorem foldlAcc_level (m base : ℕ) (s ind : Vector (Expression F) m) (leaf : Expression F) (i : Fin m) :
    Circuit.FoldlM.foldlAcc base (Vector.finRange m) (level s ind) leaf i =
      if i.val = 0 then leaf else var ⟨base + (i.val - 1) * 501 + 500⟩ := by
  have hl : ∀ (node : Expression F) (j : Fin m), (level s ind node j).localLength = 501 :=
    fun node j => level_localLength m 0 s ind node j
  simp only [Circuit.FoldlM.foldlAcc, hl, level_output, Vector.getElem_finRange]
  rw [foldl_const_eq_ite]
  split_ifs <;> rfl

theorem level_soundness (env : Environment F) (m k : ℕ) (s ind : Vector (Expression F) m)
    (node : Expression F) (i : Fin m) (hb : IsBool (ind[i].eval env))
    (h : Operations.forAllNoOffset
            { assert := fun e => Expression.eval env e = 0, lookup := fun l => l.Soundness env,
              interact := fun i => i.Guarantees env, subcircuit := fun {m} s => s.Assumptions env → s.Spec env }
            (level s ind node i k).2) :
    env.get (k + 500) = levelSpec (node.eval env) (s[i].eval env) (ind[i].eval env) ∧
    Operations.forAllNoOffset
        { interact := fun i => i.Requirements env,
          subcircuit := fun {m} s => s.channelsWithRequirements = [] ∨ s.Assumptions env }
        (level s ind node i k).2 := by
  simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
        Circomlib.IsZero.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec,
        show params_t3.nPartial = 57 from rfl] at h hb ⊢
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc, show 0 < 57 from by norm_num, ite_true] at h ⊢
  obtain ⟨h_mux, h_pos, h_isz, h_next⟩ := h
  have e0 := h_mux hb 0 (by norm_num)
  have e1 := h_mux hb 1 (by norm_num)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at e0 e1
  unfold levelSpec
  generalize poseidon params_t3 = P at h_pos ⊢
  generalize (eval env ind)[↑i] = b at hb e0 e1 ⊢
  generalize (eval env s)[↑i] = sib at e0 e1 h_isz ⊢
  generalize Expression.eval env node = nd at e0 e1 h_next ⊢
  rw [h_next, h_isz, h_pos]
  have hv : (Vector.mapRange 2 fun i => env.get (k + i)) = #v[env.get k, env.get (k + 1)] := by
    ext j hj
    match j, hj with
    | 0, _ => simp [Vector.getElem_mapRange]
    | 1, _ => simp [Vector.getElem_mapRange]
  rw [hv, e0, e1]
  by_cases hs : sib = 0
  · simp [hs]
  · by_cases hb0 : b = 0 <;> simp [hs, hb0]


theorem poseidon_localLength (x : Var (fields (3 - 1)) F) :
    ElaboratedCircuit.localLength (Circomlib.Poseidon.circuit params_t3).main
      (self := (Circomlib.Poseidon.circuit params_t3).elaborated) x = 496 := by
  have h := level_localLength 1 0 #v[0] #v[0] 0 0
  simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.IsZero.circuit] at h
  have e : ElaboratedCircuit.localLength (Circomlib.Poseidon.circuit params_t3).main
      (self := (Circomlib.Poseidon.circuit params_t3).elaborated) x =
      (Circomlib.Poseidon.circuit params_t3).localLength (Vector.mapRange 2 fun i => var { index := i }) := rfl
  omega

theorem foldl_of_step {α : Type} {n : ℕ} (x : ℕ → α) (f : α → Fin n → α)
    (h : ∀ i : Fin n, x (i.val + 1) = f (x i.val) i) : x n = Fin.foldl n f (x 0) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h0 : x 1 = f (x 0) 0 := by simpa using h 0
    rw [Fin.foldl_succ, ← h0]
    exact ih (fun k => x (k + 1)) (fun y i => f y i.succ) (fun i => h i.succ)

theorem soundness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    GeneralFormalCircuit.Soundness F (Input := Inputs maxDepth) (Output := field) (main maxDepth hn) (fun _ _ => True)
      (fun input out _ => Spec maxDepth input out) := by
  circuit_proof_start [Circomlib.LessEqThan.circuit, Circomlib.Num2Bits.circuit]
  simp only [level_localLength, poseidon_localLength, Nat.reduceAdd] at h_holds ⊢
  obtain ⟨h_le, h_one, ⟨h_range, h_bits⟩, h_levels⟩ := h_holds
  obtain ⟨h_leaf, -, h_sib, h_act⟩ := h_input
  have hbit : ∀ i : Fin maxDepth,
      Expression.eval env (Vector.mapRange maxDepth fun i => var (F := F) ⟨i₀ + 8 + i⟩)[i] =
        (Utils.Bits.fieldToBits maxDepth input_leafIndex)[i] := by
    intro i
    rw [← h_bits]
    simp [circuit_norm, Vector.getElem_mapRange]
  have hstep := fun i : Fin maxDepth => level_soundness env maxDepth (i₀ + 8 + maxDepth + i * 501)
    input_var_siblings _ _ i (by rw [hbit i]; exact Utils.Bits.fieldToBits_bits i i.isLt) (h_levels i)
  refine ⟨⟨h_range, ?_, ?_⟩, fun i => (hstep i).2⟩
  · let x : ℕ → F := fun j =>
      Expression.eval env (if j = 0 then input_var_leaf else var ⟨i₀ + 8 + maxDepth + (j - 1) * 501 + 500⟩)
    have hx0 : x 0 = input_leaf := by simp [x, h_leaf]
    have hfin : Expression.eval env (Fin.foldl maxDepth
        (fun acc i => var (F := F) ⟨i₀ + 8 + maxDepth + ↑i * 501 + 2 + 496 + 2⟩) input_var_leaf) = x maxDepth := by
      rw [foldl_const_eq_ite]
      by_cases h0 : maxDepth = 0
      · simp [x, h0]
      · simp only [x, h0, ↓reduceDIte, ↓reduceIte]
    rw [hfin, rootSpec, ← hx0]
    apply foldl_of_step
    intro i
    have h1 := (hstep i).1
    rw [foldlAcc_level, hbit i] at h1
    have hs : Expression.eval env input_var_siblings[i] = input_siblings[i] := by
      rw [← h_sib]; simp [circuit_norm]
    rw [hs] at h1
    simp only [x, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact h1
  · intro hm ha
    have hmp : maxDepth < BN254_PRIME := lt_trans (Nat.lt_two_pow_self) hn
    have hval : ZMod.val (maxDepth : F) = maxDepth := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmp]
    rw [hval] at h_le
    have := h_le ⟨ha, hm⟩
    rw [h_one] at this
    by_contra hc
    simp only [hc, ↓reduceIte] at this
    exact one_ne_zero this

theorem level_completeness (env : ProverEnvironment F) (m k : ℕ) (s ind : Vector (Expression F) m)
    (node : Expression F) (i : Fin m) (hb : IsBool (ind[i].eval env.toEnvironment))
    (h : env.UsesLocalWitnessesCompleteness k (level s ind node i k).2) :
    Operations.forAllNoOffset
      { assert := fun e => Expression.eval env.toEnvironment e = 0,
        lookup := fun l => l.Completeness env.toEnvironment, interact := fun i => i.Guarantees env.toEnvironment,
        subcircuit := fun {m} s => s.ProverAssumptions env }
      (level s ind node i k).2 := by
  simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
        Circomlib.IsZero.circuit, Circomlib.Poseidon.circuit,
        show params_t3.nPartial = 57 from rfl] at h hb ⊢
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc, show 0 < 57 from by norm_num, ite_true] at h ⊢
  exact ⟨hb, h.2.2.2⟩

theorem completeness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    GeneralFormalCircuit.Completeness F (Input := Inputs maxDepth) (Output := field) (main maxDepth hn)
      (fun input _ _ => ProverAssumptions maxDepth input) (fun _ _ _ => True) := by
  circuit_proof_start [Circomlib.LessEqThan.circuit, Circomlib.Num2Bits.circuit]
  simp only [level_localLength] at h_env ⊢
  obtain ⟨h_le, h_num, h_lv⟩ := h_env
  obtain ⟨hr, hd, hm⟩ := h_assumptions
  have hmp : maxDepth < BN254_PRIME := lt_trans (Nat.lt_two_pow_self) hn
  have hval : ZMod.val (maxDepth : F) = maxDepth := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmp]
  rw [hval] at h_le
  have h_bits := (h_num hr).2
  have hbit : ∀ i : Fin maxDepth,
      Expression.eval env.toEnvironment (Vector.mapRange maxDepth fun i => var (F := F) ⟨i₀ + 8 + i⟩)[i] =
        (Utils.Bits.fieldToBits maxDepth input_leafIndex)[i] := by
    intro i
    rw [← h_bits]
    simp [circuit_norm, Vector.getElem_mapRange]
  refine ⟨⟨by omega, by rw [hval]; omega⟩, ?_, hr, fun i => level_completeness env maxDepth _ _ _ _ i
    (by rw [hbit i]; exact Utils.Bits.fieldToBits_bits i i.isLt) (h_lv i)⟩
  rw [h_le ⟨by omega, by omega⟩]
  simp only [hd, ↓reduceIte]

theorem poseidon_localLength' (x : Var (fields (3 - 1)) F) :
    (Circomlib.Poseidon.circuit params_t3).localLength x = 496 := poseidon_localLength x

theorem poseidon_output (x : Var (fields (3 - 1)) F) (o : ℕ) :
    (Circomlib.Poseidon.circuit params_t3).output x o = var ⟨o + 495⟩ := by
  simp only [circuit_norm, Circomlib.Poseidon.circuit, Circomlib.Poseidon.elaborated,
    show params_t3.nPartial = 57 from rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd, show 0 < 57 from by norm_num, ite_true]

theorem level_computable (env env' : ProverEnvironment F) (P : Prop) (m k : ℕ)
    (s ind : Vector (Expression F) m) (node : Expression F) (i : Fin m)
    (h : P → env.AgreesBelow k env' →
      node.eval env.toEnvironment = node.eval env'.toEnvironment ∧
      s[i].eval env.toEnvironment = s[i].eval env'.toEnvironment ∧
      ind[i].eval env.toEnvironment = ind[i].eval env'.toEnvironment) :
    Operations.forAll k
      { witness := fun n _ compute => P → env.AgreesBelow n env' → compute.eval env = compute.eval env',
        subcircuit := fun n _ subcircuit => P → subcircuit.ComputableWitnesses n env env' }
      (level s ind node i k).2 := by
  simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
        Circomlib.IsZero.circuit, poseidon_localLength', poseidon_output]
  refine ⟨fun hP => ?_, fun hP => ?_, fun hP => ?_, fun hP hA => ?_, fun hP => ?_⟩
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro hA
    obtain ⟨h1, h2, h3⟩ := h hP hA
    simp only [circuit_norm] at h1 h2 h3 ⊢
    simp only [h1, h2, h3, and_self]
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro hA
    simp only [circuit_norm]
    rw [Vector.ext_iff]
    intro j hj
    simp only [Vector.getElem_mapRange]
    exact hA.get_eq (by omega)
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro hA
    have h2 := (h hP (hA.of_le (by omega))).2.1
    simp only [circuit_norm] at h2 ⊢
    exact h2
  · have h1 := (h hP (hA.of_le (by omega))).1
    simp (disch := omega) only [h1, hA.get_eq]
  · simp only [circuit_norm, Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
      Operations.forAll_toFlat_iff, Operations.forAllFlat, Gadgets.Equality.circuit, Gadgets.Equality.main]
    simp [circuit_norm, poseidon_localLength']

theorem computableWitnesses (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    FormalCircuitBase.ComputableWitnesses (F := F) (Input := Inputs maxDepth) (Output := field) (main maxDepth hn) := by
  rintro n ⟨leaf, leafIndex, siblings, actualDepth⟩ env env'
  simp only [circuit_norm, main, Circomlib.LessEqThan.circuit, Circomlib.Num2Bits.circuit]
  simp only [level_localLength, level_output]
  refine ⟨⟨fun hI => ?_, fun hI => ?_, fun hI => ?_, fun i => ?_⟩, fun hI hA => ?_⟩
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro _
    simp only [circuit_norm, hI.2.2.2]
  · simp only [circuit_norm, Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
      Operations.forAll_toFlat_iff, Operations.forAllFlat, Gadgets.Equality.circuit, Gadgets.Equality.main]
  · apply GeneralFormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro _
    simp only [circuit_norm, hI.2.1]
  · apply level_computable
    intro hI hA
    refine ⟨?_, ?_, ?_⟩
    · rw [foldlAcc_level]
      split_ifs with h0
      · exact hI.1
      · simp only [circuit_norm]
        exact hA.get_eq (by omega)
    · have := congrArg (·[i.val]) hI.2.2.1
      simp only [circuit_norm] at this ⊢
      exact this
    · simp only [circuit_norm, Vector.getElem_mapRange]
      exact hA.get_eq (by omega)
  · simp only
    rw [foldl_const_eq_ite]
    split_ifs with h0
    · exact hI.1
    · simp only [circuit_norm]
      have hpos : 0 < maxDepth := Nat.pos_of_ne_zero h0
      simp only [hpos, ↓reduceDIte] at hA
      exact hA.get_eq (by omega)

theorem requirementsChannelsLawful (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (Inputs maxDepth) F) (offset : ℕ) :
    ((main maxDepth hn input).operations offset).RequirementsChannelsLawful
      (elaborated maxDepth hn).channelsWithGuarantees [] := by
  have hP : (Circomlib.Poseidon.circuit params_t3).channelsWithRequirements = [] := rfl
  simp only [circuit_norm, main, Circomlib.LessEqThan.circuit, Circomlib.Num2Bits.circuit]
  simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.IsZero.circuit, hP]

def circuit (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    GeneralFormalCircuit F (Inputs maxDepth) field where
  main := main maxDepth hn
  elaborated := elaborated maxDepth hn
  Spec input out _ := Spec maxDepth input out
  ProverAssumptions input _ _ := ProverAssumptions maxDepth input
  soundness := soundness maxDepth hn
  completeness := completeness maxDepth hn
  requirementsChannelsLawful := requirementsChannelsLawful maxDepth hn
  computableWitnesses := computableWitnesses maxDepth hn

end PP.MerkleTree
