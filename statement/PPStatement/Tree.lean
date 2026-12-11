import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log

/-!
# The LeanIMT and membership in it

The tree model the statement uses. Generic in the type `F` of
node values and in the node hash `h`, so that the two membership theorems in `Membership.lean`
hold for every hash. In this file and in `Membership.lean`, `F` is a type variable; everywhere
else it is the field `PPStatement.F` of `Basic.lean`.

A second model of the same tree, as the contract's insertion algorithm, is in `Contract.lean`.

Sources are cited as `file:line` in the pinned release of `privacy-pools-core`.
-/

namespace PPStatement

universe u
variable {F : Type u}

/-! ## The LeanIMT, as the contract builds it

`State.sol:20,61` keeps the state as a zk-kit `LeanIMT`; the ASP root is the root of a LeanIMT of
approved labels (`docs/docs/layers/asp.md`, `packages/contracts/test/integration/IntegrationBase.sol:225`).
The LeanIMT rule: at each level, nodes are paired left to right; a pair is hashed with `h2`; a last
node without a sibling is lifted to the next level unchanged. The root of one leaf is the leaf.
The empty tree has no root (the contract's value 0 is never accepted: `State.sol:162`,
`Entrypoint.sol:95`). -/

/-- One level up. -/
def levelUp (h : F → F → F) : List F → List F
  | a :: b :: rest => h a b :: levelUp h rest
  | l => l

theorem levelUp_length_le (h : F → F → F) : ∀ l : List F, (levelUp h l).length ≤ l.length
  | a :: b :: rest => by
      simp only [levelUp, List.length_cons]
      have := levelUp_length_le h rest
      omega
  | [] => by simp [levelUp]
  | [_] => by simp [levelUp]

/-- The root of a LeanIMT with leaves `l` (in insertion order). -/
def imtRoot (h : F → F → F) : List F → Option F
  | [] => none
  | [a] => some a
  | a :: b :: rest => imtRoot h (h a b :: levelUp h rest)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

/-- The pairs hashed on one level. -/
def levelPairs : List F → List (F × F)
  | a :: b :: rest => (a, b) :: levelPairs rest
  | _ => []

/-- Every pair hashed while computing the root of `l`. -/
def imtPairs (h : F → F → F) : List F → List (F × F)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: levelPairs rest ++ imtPairs h (h a b :: levelUp h rest)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

/-- The LeanIMT depth for `n` leaves: the least `d` with `n ≤ 2^d`
(zk-kit `InternalLeanIMT._insert`; `State.sol:107`). -/
def imtDepth (n : ℕ) : ℕ := Nat.clog 2 n

/-- The contract's limit on tree depth. `State.sol:37`. -/
def MAX_TREE_DEPTH : ℕ := 32

/-! ## Membership, without a path format

A Merkle proof, whatever its encoding, means: starting from `x`, hash with a sibling on the left
or on the right, some number of times, and reach the root. Levels where a LeanIMT node is lifted
contribute no step. This is the semantic content only; how siblings, indices, padding and the depth
signal encode it is left open (design rule 4). -/

/-- One hashing step: the sibling, and whether the current node is the left child. -/
structure Step (F : Type u) where
  sibling : F
  isLeft : Bool

/-- The pair a step hashes. -/
def Step.pair (st : Step F) (x : F) : F × F :=
  if st.isLeft then (x, st.sibling) else (st.sibling, x)

/-- Apply a list of steps, bottom up. -/
def climb (h : F → F → F) (x : F) : List (Step F) → F
  | [] => x
  | st :: rest => climb h (h (st.pair x).1 (st.pair x).2) rest

/-- Every pair hashed along a path. -/
def pathPairs (h : F → F → F) (x : F) : List (Step F) → List (F × F)
  | [] => []
  | st :: rest => st.pair x :: pathPairs h (h (st.pair x).1 (st.pair x).2) rest

/-- "`x` reaches the root `R`": the explicit-witness form of membership. -/
def Reaches (h : F → F → F) (x R : F) : Prop := ∃ path : List (Step F), climb h x path = R

/-- What reaching the root of the tree the contract built means: `x` is a leaf, unless the path
itself exhibits one of three hash events, each named from the path and the tree:
(a) `x` equals a hashed node of the tree;
(b) a pair on the path hashes to a leaf;
(c) a pair on the path and a different pair of the tree hash to the same value.
For the state tree (a) and (b) are cross-collisions between `h2` and `h3`; for the ASP tree, whose
leaves are labels, see assumption S2 in `ASSUMPTIONS.md`. -/
def MemberOrBreak (h : F → F → F) (L : List F) (x : F) (path : List (Step F)) : Prop :=
  x ∈ L ∨
  (∃ q ∈ imtPairs h L, h q.1 q.2 = x) ∨
  (∃ p ∈ pathPairs h x path, h p.1 p.2 ∈ L) ∨
  (∃ p ∈ pathPairs h x path, ∃ q ∈ imtPairs h L, p ≠ q ∧ h p.1 p.2 = h q.1 q.2)

/-- M1, the security reading of membership. Statement-side fact, independent of any circuit:
a path from `x` to the root of `L` makes `x` a leaf of `L`, or exhibits a named hash event. -/
def MembershipSound (h : F → F → F) : Prop :=
  ∀ (L : List F) (x R : F) (path : List (Step F)),
    imtRoot h L = some R → climb h x path = R → MemberOrBreak h L x path

/-- M2, the converse: every leaf of every non-empty LeanIMT has a path to the root with at most
`imtDepth` steps. This is what an honest user relies on. -/
def MembershipComplete (h : F → F → F) : Prop :=
  ∀ (L : List F) (x R : F), imtRoot h L = some R → x ∈ L →
    ∃ path : List (Step F), climb h x path = R ∧ path.length ≤ imtDepth L.length

end PPStatement
