import PP.Circuit.Commitment
import PP.Circuit.Withdraw
import PPStatement

/-!
# The top theorem: statement and instantiation

Against the statement in `statement/` (package `PPStatement`).

The conclusion is `PPStatement.Holds H (PPStatement.WAcceptsOf Sat pathOf) CAccepts`.
`PPStatement/Statement.lean` fixes how `H`, `Sat`, `pathOf` and `CAccepts` must be defined
(rules 1 to 5); this file follows them:

1. `H.h1`, `H.h2`, `H.h3` are `Specs.PoseidonOptimized.poseidon` at `params_t2/t3/t4`: what the
   copy's one-, two- and three-input Poseidon components compute (`Circomlib.Poseidon.soundness`,
   kernel-checked). That these equal circomlib's Poseidon is tested, not proved (REPORT.md).
2. `Sat pub i`: there is an assignment `env` of every variable of the copied withdrawal circuit
   (`PP.Withdraw.main 32`, inputs at variables 0 to 77, as exported) that satisfies every flat
   constraint (`Operations.ConstraintsHold`, subcircuits included), whose eight public signals
   are `pub` and whose ten private inputs are `i`. `pathOf` reads a path off one tree's
   `MerkleInput`. `WAccepts = WAcceptsOf Sat pathOf`, literally.
3. `CAccepts pub w`: the same for the copied commitment circuit (`PP.Commitment.main`, inputs at
   variables 0 to 3): four public signals `pub`, private inputs `nullifier`, `secret` = `w`.
4. The same `Sat`, `pathOf` and `CAccepts` serve soundness and completeness.
5. No hypothesis about `H`: rule 1 is proved (the Poseidon soundness theorem), not assumed.

Lookups: `Operations.ConstraintsHold` has a clause for lookups as well as for
assertions. The copies have none: CLean's R1CS export fails on any lookup
(`Clean/Backends/Circom/R1CS.lean:80`, "lookup constraints cannot be represented in R1CS"), and
both copies export without error (`PP/Export/Commitment.lean`, `PP/Export/Withdraw.lean`). So in
`CAccepts` and `Sat` the lookup clause is empty and only the assertions constrain. This is shown
by running the export, not proved in Lean.

The two field types are the same: `PPStatement.F = ZMod SNARK_SCALAR_FIELD` and
`Specs.Poseidon.F = ZMod BN254_PRIME` with the same numeral (`field_eq`, by `rfl`).
-/

namespace PP.Main

open Specs.Poseidon (BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)

abbrev F := Specs.Poseidon.F

theorem field_eq : PPStatement.F = Specs.Poseidon.F := rfl

/-! ## Rule 1: the hashes -/

def H : PPStatement.Hashes where
  h1 a := poseidon params_t2 #v[a]
  h2 a b := poseidon params_t3 #v[a, b]
  h3 a b c := poseidon params_t4 #v[a, b, c]

/-! ## The path function of rule 2

`pathOf : PPStatement.MerkleInput → List Step`: one step per level whose sibling is non-zero,
bottom up; the node is on the left when the level's index bit is 0 (bits of `index`, as many as
there are siblings). A zero sibling is no step: the template passes the node up unchanged
(`PP.MerkleTree.levelSpec`). It reads the tree's siblings and index; the depth signal is in its
input and not used, because the template's hashing does not read it. It mentions no hash and no
Poseidon, is not `noncomputable`, and the kernel evaluates it (`pathOf_computes`). -/

def pathOf (m : PPStatement.MerkleInput) : List (PPStatement.Step PPStatement.F) :=
  -- the same field, spelled `Specs.Poseidon.F` so that CLean's `Fact` instances apply
  let siblings : List F := m.siblings
  let index : F := m.index
  (List.finRange siblings.length).filterMap fun i =>
    if siblings.get i = 0 then none
    else some ⟨siblings.get i,
      decide ((Utils.Bits.fieldToBits siblings.length index).get i = 0)⟩

/-- `pathOf` computes: the kernel evaluates it on a small input (siblings `[5, 0, 7]`, index
`6 = 0b110`): level 0 is a step with the node on the left, level 1 has a zero sibling and is no
step, level 2 is a step with the node on the right. `#print axioms PP.Main.pathOf` lists
`Classical.choice` through proof terms of the instances it uses (rule 2 allows this). -/
theorem pathOf_computes :
    (pathOf ⟨[5, 0, 7], 6, 3⟩).map (fun st => (st.sibling.val, st.isLeft)) =
      [(5, true), (7, false)] := by
  decide +kernel

/-! ## Rule 3: the commitment circuit -/

namespace Commitment

def numInputs : ℕ := 4
def inputVars : Var PP.Commitment.Inputs F := varFromOffset PP.Commitment.Inputs 0
def ops : Operations F := (PP.Commitment.main inputVars).operations numInputs
def outputVars : Var PP.Commitment.Outputs F := (PP.Commitment.main inputVars).output numInputs

end Commitment

def CAccepts (pub : PPStatement.CommitmentPublic) (w : PPStatement.CommitmentWitness) : Prop :=
  ∃ env : Environment F,
    Commitment.ops.ConstraintsHold env ∧
    eval env Commitment.inputVars =
      { value := pub.value, label := pub.label, nullifier := w.nullifier, secret := w.secret } ∧
    eval env Commitment.outputVars =
      { commitment := pub.commitmentHash, nullifierHash := pub.nullifierHash }

/-! ## Rule 2: the withdrawal circuit, deployed at depth 32 -/

namespace Withdraw

def depth : ℕ := 32

theorem two_pow_depth_lt : 2^depth < BN254_PRIME := by
  unfold depth BN254_PRIME BN254.scalarFieldSize; norm_num

def numInputs : ℕ := 12 + 2 * depth + 2
def inputVars : Var (PP.Withdraw.Inputs depth) F := varFromOffset (PP.Withdraw.Inputs depth) 0
def ops : Operations F := (PP.Withdraw.main depth two_pow_depth_lt inputVars).operations numInputs
def outputVars : Var PP.Withdraw.Outputs F :=
  (PP.Withdraw.main depth two_pow_depth_lt inputVars).output numInputs

end Withdraw

/-- Rule 2: some assignment of every variable of the copied withdrawal circuit satisfies every
flat constraint, its eight public signals are `pub` and its ten private inputs are `i` (sibling
vectors as their lists of entries). Nothing else. -/
def Sat (pub : PPStatement.WithdrawPublic) (i : PPStatement.WithdrawInputs) : Prop :=
  ∃ env : Environment F,
    Withdraw.ops.ConstraintsHold env ∧
    (let e := eval env Withdraw.inputVars
     -- the eight public signals
     e.withdrawnValue = pub.withdrawnValue ∧ e.stateRoot = pub.stateRoot ∧
     e.stateTreeDepth = pub.stateTreeDepth ∧ e.ASPRoot = pub.ASPRoot ∧
     e.ASPTreeDepth = pub.ASPTreeDepth ∧ e.context = pub.context ∧
     -- the ten private inputs
     e.label = i.label ∧ e.existingValue = i.existingValue ∧
     e.existingNullifier = i.existingNullifier ∧ e.existingSecret = i.existingSecret ∧
     e.newNullifier = i.newNullifier ∧ e.newSecret = i.newSecret ∧
     e.stateSiblings.toList = i.stateSiblings ∧ e.stateIndex = i.stateIndex ∧
     e.ASPSiblings.toList = i.ASPSiblings ∧ e.ASPIndex = i.ASPIndex) ∧
    eval env Withdraw.outputVars =
      { newCommitmentHash := pub.newCommitmentHash,
        existingNullifierHash := pub.existingNullifierHash }

/-- Rule 2, literally. -/
def WAccepts : PPStatement.WithdrawPublic → PPStatement.WithdrawWitness → Prop :=
  PPStatement.WAcceptsOf Sat pathOf

/-! ## The top theorem's statement -/

/-- The proposition the top theorem proves (rule 2 and rule 5 of the statement). Proved as
`PP.Top.top` (`PP/Top/Main.lean`). -/
def TopStatement : Prop := PPStatement.Holds H (PPStatement.WAcceptsOf Sat pathOf) CAccepts

end PP.Main
