import PPStatement.Basic
import PPStatement.Tree

/-!
# The contract's side: the tree as it is inserted into, and the pool state

Context for the statement, not part of what the proof side must
establish: no property in `Statement.lean` mentions a definition of this file. It records, as
Lean, what the contract does around the two proofs, so that the assumptions in `ASSUMPTIONS.md`
have a precise meaning, and it is the model for the test vectors in `Vectors.lean`.

Paths are relative to `packages/` of the pinned release of `privacy-pools-core` unless they start
with `ref/` (a public copy of `@zk-kit/lean-imt.sol` 2.0.0, the version pinned in
`contracts/package.json:43`, kept in this repo under `ref/`). `GUESS` marks a definition
with no source line.

Names: the insertion loop is `insertClimb` (`climb` is the path
walk); the level-by-level reading is `imtRoot` (`Tree.lean`); `TreeAgree` states that
the two agree.
-/

namespace PPStatement

variable (H : Hashes)

/-! ## The LeanIMT as the contract builds it

`State.sol:61` holds a `LeanIMTData`; `State.sol:136-152` inserts with `InternalLeanIMT._insert`
(`ref/InternalLeanIMT-2.0.0.sol:40-83`); the root is `sideNodes[depth]` (`:342-344`); membership
is `leaves[leaf] != 0` (`:321-323`). -/

/-- The storage of `LeanIMTData`. `leaves` replaces the mapping `leaf ↦ index + 1` by the list of
inserted leaves in insertion order; `_has` only asks whether the mapping entry is non-zero. -/
structure IMT where
  size : ℕ
  depth : ℕ
  sideNodes : ℕ → F
  leaves : List F

/-- An empty tree: all storage zero. -/
def IMT.empty : IMT := ⟨0, 0, fun _ => 0, []⟩

/-- The loop of `_insert`, `ref/InternalLeanIMT-2.0.0.sol:63-75`: for `level < depth`, if bit
`level` of `index` is 1 hash `sideNodes[level]` on the left, else store the node in
`sideNodes[level]`. Returns the final node and the side nodes. -/
def insertClimb (index depth : ℕ) (leaf : F) (side : ℕ → F) : F × (ℕ → F) :=
  (List.range depth).foldl
    (fun acc level =>
      if (index >>> level) % 2 = 1 then (H.h2 (acc.2 level) acc.1, acc.2)
      else (acc.1, Function.update acc.2 level acc.1))
    (leaf, side)

/-- `_insert` without its three revert checks, `ref/InternalLeanIMT-2.0.0.sol:49-82`. -/
def IMT.push (t : IMT) (leaf : F) : IMT :=
  let index := t.size
  let d := if 2 ^ t.depth < index + 1 then t.depth + 1 else t.depth
  let r := insertClimb H index d leaf t.sideNodes
  { size := index + 1, depth := d, sideNodes := Function.update r.2 d r.1,
    leaves := t.leaves ++ [leaf] }

/-- `_insert` with its checks, `ref/InternalLeanIMT-2.0.0.sol:40-47`: reverts (`none`) on a zero
leaf or a leaf already present. The check `leaf >= SNARK_SCALAR_FIELD` (`:41`) is vacuous on `F`;
that every leaf the pool inserts is below `r` is K7 in `ASSUMPTIONS.md`. -/
def IMT.insert (t : IMT) (leaf : F) : Option IMT :=
  if leaf = 0 ∨ leaf ∈ t.leaves then none else some (t.push H leaf)

/-- `_root`: `sideNodes[depth]`, `ref/InternalLeanIMT-2.0.0.sol:342-344`. -/
def IMT.root (t : IMT) : F := t.sideNodes t.depth

/-- `_has`: `leaves[leaf] != 0`, `ref/InternalLeanIMT-2.0.0.sol:321-323`. -/
def IMT.has (t : IMT) (leaf : F) : Prop := leaf ∈ t.leaves

/-- Insert a list of leaves in order, without checks. -/
def IMT.pushAll (L : List F) : IMT := L.foldl (IMT.push H) IMT.empty

/-- Insert a list of leaves in order, with the contract's checks (`none` if any insert reverts). -/
def IMT.build (L : List F) : Option IMT := L.foldlM (IMT.insert H) IMT.empty

/-- The LeanIMT root of a leaf list in insertion order. Used for both trees: the state tree
(contract, above) and the ASP tree (built off-chain with `@zk-kit/lean-imt` and Poseidon over 2
inputs, `sdk/src/crypto.ts:156-184`; the ASP side is GUESS beyond that: the contract only stores
the root, `contracts/src/contracts/Entrypoint.sol:95-103`). The empty list has root 0. -/
def leanRoot (L : List F) : F := (IMT.pushAll H L).root

/-- The depth the contract records for a leaf list (`_merkleTree.depth`, `State.sol:106-108`). -/
def leanDepth (L : List F) : ℕ := (IMT.pushAll H L).depth

/-- The contract's insertion algorithm and the level-by-level tree of `Tree.lean` agree: same root
and same depth, for every non-empty leaf list. Proved: `treeAgree` in `TreeAgree.lean`.
What stays assumed is that `IMT.push` is the contract's code: S4 in `ASSUMPTIONS.md`. -/
def TreeAgree : Prop :=
  ∀ L : List F, L ≠ [] →
    imtRoot H.h2 L = some (leanRoot H L) ∧ leanDepth H L = imtDepth L.length

/-! ## The pool state, as `State.sol` and `PrivacyPool.sol` keep it -/

/-- `ROOT_HISTORY_SIZE = 64`, `State.sol:35`. -/
def ROOT_HISTORY_SIZE : ℕ := 64

/-- Pool storage that the proofs touch (`State.sol:51-66`). `Addr` is the address type. -/
structure PoolState (Addr : Type) where
  /-- `nonce`, `State.sol:51`. -/
  nonce : ℕ
  /-- `dead`, `State.sol:53`. -/
  dead : Bool
  /-- `roots`, `State.sol:56`: ring buffer of the last 64 roots (zero where never written). -/
  roots : ℕ → F
  /-- `currentRootIndex`, `State.sol:58`. -/
  currentRootIndex : ℕ
  /-- `_merkleTree`, `State.sol:61`. -/
  tree : IMT
  /-- `nullifierHashes`, `State.sol:64`: the spent ones. -/
  spent : Finset F
  /-- `depositors`, `State.sol:66`: label ↦ depositor (`none` = `address(0)`). -/
  depositors : F → Option Addr

variable {Addr : Type}

/-- Storage at deployment. -/
def PoolState.initial : PoolState Addr :=
  ⟨0, false, fun _ => 0, 0, IMT.empty, ∅, fun _ => none⟩

/-- `_insert`, `State.sol:136-152`: tree insert, revert if depth passes 32, record the root. -/
def PoolState.insertLeaf (s : PoolState Addr) (leaf : F) : Option (PoolState Addr) :=
  match s.tree.insert H leaf with
  | none => none
  | some t =>
    if MAX_TREE_DEPTH < t.depth then none
    else
      let next := (s.currentRootIndex + 1) % ROOT_HISTORY_SIZE
      some { s with tree := t, roots := Function.update s.roots next t.root,
                    currentRootIndex := next }

/-- `_isKnownRoot`, `State.sol:161-173`. The loop visits 64 consecutive ring indices downward from
`currentRootIndex`, which is always `< 64`, so it visits every slot `0..63`. -/
def PoolState.isKnownRoot (s : PoolState Addr) (r : F) : Prop :=
  r ≠ 0 ∧ ∃ i < ROOT_HISTORY_SIZE, s.roots i = r

/-- `_spend`, `State.sol:123-129`: revert if spent, else mark. -/
def PoolState.spend (s : PoolState Addr) (n : F) : Option (PoolState Addr) :=
  if n ∈ s.spent then none else some { s with spent := insert n s.spent }

/-- `deposit`, `PrivacyPool.sol:82-107`, as called by the Entrypoint. `labelOf k` stands for
`uint256(keccak256(abi.encodePacked(SCOPE, k))) % SNARK_SCALAR_FIELD` (`:93`). `value` and
`precommitment` are the raw `uint256` arguments; casting the precommitment into `F` is a GUESS
about `PoseidonT4` on inputs `≥ r` (`ASSUMPTIONS.md`, the first note under "Noted"). Returns the
new state and the commitment. -/
def PoolState.deposit (labelOf : ℕ → F) (s : PoolState Addr) (depositor : Addr)
    (value precommitment : ℕ) : Option (PoolState Addr × F) :=
  if s.dead then none
  else if 2 ^ 128 - 1 ≤ value then none
  else
    let label := labelOf (s.nonce + 1)
    let c := H.h3 (value : F) label (precommitment : F)
    let s1 := { s with nonce := s.nonce + 1,
                       depositors := Function.update s.depositors label (some depositor) }
    (s1.insertLeaf H c).map (fun s2 => (s2, c))

/-- The checks of `validWithdrawal` and `withdraw`, `PrivacyPool.sol:43-61,110-129`, on the eight
public signals in `ProofLib.sol:21-28` order. `contextOk` is the check at `:48` (keccak of the
`Withdrawal` struct and `SCOPE`), `aspLatest` is `ENTRYPOINT.latestRoot()` (`:59`),
`verified` is the Groth16 verifier's answer (`:115`), `senderIsProcessooor` is `:45`.
Returns the new state and the amount pushed to the processooor (`:124`). -/
noncomputable def PoolState.withdraw (s : PoolState Addr) (pub : Fin 8 → F)
    (senderIsProcessooor contextOk : Prop) (aspLatest : F) (verified : Prop) :
    Option (PoolState Addr × ℕ) :=
  open Classical in
  if ¬ senderIsProcessooor then none
  else if ¬ contextOk then none
  else if MAX_TREE_DEPTH < (pub 4).val ∨ MAX_TREE_DEPTH < (pub 6).val then none
  else if ¬ s.isKnownRoot (pub 3) then none
  else if pub 5 ≠ aspLatest then none
  else if ¬ verified then none
  else
    match s.spend (pub 1) with
    | none => none
    | some s1 => (s1.insertLeaf H (pub 0)).map (fun s2 => (s2, (pub 2).val))

/-- `ragequit`, `PrivacyPool.sol:132-150`, on the four public signals in `ProofLib.sol:120-123`
order. Returns the new state and the amount pushed to the caller (`:147`). -/
noncomputable def PoolState.ragequit (s : PoolState Addr) (pub : Fin 4 → F) (sender : Addr)
    (verified : Prop) : Option (PoolState Addr × ℕ) :=
  open Classical in
  if s.depositors (pub 3) ≠ some sender then none
  else if ¬ verified then none
  else if pub 0 ∉ s.tree.leaves then none
  else (s.spend (pub 1)).map (fun s1 => (s1, (pub 2).val))

end PPStatement
