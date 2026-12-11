import PPStatement.Statement
import PPStatement.Contract

/-!
# Test vectors from the sources' own tests

Paths are relative to `packages/` of the pinned release of `privacy-pools-core`.

No source test pins a Poseidon output as a literal. The concrete data with hashes in it is the
mainnet state-tree dump `contracts/test/upgrades/leaves_and_roots.csv`: 1283 rows
`(id, _root, _index, _leaf)`, where `_index` is the tree size after the insert (the `LeafInserted`
event, `State.sol:151`). Sorted by `_index` it is the insertion order. Below are the first five
rows and the last.

What is evaluated here: everything that needs no hash (the one-leaf root; the tree shapes for up to
five leaves, for any hash; the agreement of the two tree models on those shapes; the SDK fixtures'
arithmetic). What is left to the proof side: the equations `CsvVector k`, which need Poseidon over
two inputs (`Hashes.h2`), and `DepositVector`, which needs Poseidon over three (`Hashes.h3`) and
three numbers from the chain.
-/

namespace PPStatement

variable (H : Hashes)

/-! ## Tree shapes, for any hash -/

theorem leanRoot_nil : leanRoot H [] = 0 := rfl

/-- One leaf: the root is the leaf. -/
theorem leanRoot_one (a : F) : leanRoot H [a] = a := rfl

theorem leanRoot_two (a b : F) : leanRoot H [a, b] = H.h2 a b := rfl

/-- Three leaves: the lone third leaf is carried up unhashed. -/
theorem leanRoot_three (a b c : F) : leanRoot H [a, b, c] = H.h2 (H.h2 a b) c := by
  simp [leanRoot, IMT.pushAll, IMT.push, insertClimb, IMT.root, IMT.empty, Function.update,
    List.range_succ]

theorem leanRoot_four (a b c d : F) :
    leanRoot H [a, b, c, d] = H.h2 (H.h2 a b) (H.h2 c d) := by
  simp [leanRoot, IMT.pushAll, IMT.push, insertClimb, IMT.root, IMT.empty, Function.update,
    List.range_succ]

theorem leanRoot_five (a b c d e : F) :
    leanRoot H [a, b, c, d, e] = H.h2 (H.h2 (H.h2 a b) (H.h2 c d)) e := by
  simp [leanRoot, IMT.pushAll, IMT.push, insertClimb, IMT.root, IMT.empty, Function.update,
    List.range_succ]

theorem leanDepth_five (a b c d e : F) : leanDepth H [a, b, c, d, e] = 3 := by
  simp [leanDepth, IMT.pushAll, IMT.push, IMT.empty]

/-! ## The two tree models agree on these shapes (`TreeAgree` for up to five leaves) -/

theorem imtRoot_one (a : F) : imtRoot H.h2 [a] = some (leanRoot H [a]) := by
  simp [imtRoot, leanRoot_one]

theorem imtRoot_two (a b : F) : imtRoot H.h2 [a, b] = some (leanRoot H [a, b]) := by
  simp [imtRoot, levelUp, leanRoot_two]

theorem imtRoot_three (a b c : F) : imtRoot H.h2 [a, b, c] = some (leanRoot H [a, b, c]) := by
  simp [imtRoot, levelUp, leanRoot_three]

theorem imtRoot_four (a b c d : F) :
    imtRoot H.h2 [a, b, c, d] = some (leanRoot H [a, b, c, d]) := by
  simp [imtRoot, levelUp, leanRoot_four]

theorem imtRoot_five (a b c d e : F) :
    imtRoot H.h2 [a, b, c, d, e] = some (leanRoot H [a, b, c, d, e]) := by
  simp [imtRoot, levelUp, leanRoot_five]

theorem imtDepth_five (a b c d e : F) :
    leanDepth H [a, b, c, d, e] = imtDepth [a, b, c, d, e].length := by
  rw [leanDepth_five]; show 3 = Nat.clog 2 5; decide

/-! ## The mainnet state-tree dump, `contracts/test/upgrades/leaves_and_roots.csv` -/

/-- `_leaf` of the rows with `_index` 1..5 (the first five inserts). -/
def csvLeaves : List F :=
  [ 3614506223834404582640014491139761496223656995176678669594431606502209524866,
    9595133584271464453297754520156585386191109122782050679299300687731660098317,
    236263092571818381081591199900765117726401859137530290927501426608540278734,
    7017657999359312430412574757410526360895120801087968341500657162287856171614,
    21814987082944026670196755786634321936859234701198249315151011594175025441477 ]

/-- `_root` of the rows with `_index` 1..5. -/
def csvRoots : List F :=
  [ 3614506223834404582640014491139761496223656995176678669594431606502209524866,
    1231064313639024572235008905753782844695983133692625071660986898790084149356,
    5229480556215898615150458212632589959238555112955693068770784897443412903100,
    16661114337931098928478577497088160626439922468982802420157537648939965716193,
    1702135262508920139199711191918328542808139816813382249491729104334142480297 ]

/-- The last row, `_index` 1283: `(root, leaf)`. Checking it needs all 1283 leaves (the CSV). -/
def csvLast : F × F :=
  (16594294487868207297451598886748596826505028226732687740344032315499144076573,
   18385597610665946348085619093879997852718391201522495717357929645071501696148)

/-- Vector `k` (1 ≤ k ≤ 5): the root after the first `k` inserts. For the proof side, with
`H.h2` = Poseidon over two inputs. -/
def CsvVector (k : ℕ) : Prop := leanRoot H (csvLeaves.take k) = csvRoots.getD (k - 1) 0

/-- Vector 1 needs no hash. -/
theorem csvVector_one : CsvVector H 1 := rfl

/-- What vectors 2..5 say, as Poseidon equations. -/
theorem csvVector_two_iff :
    CsvVector H 2 ↔
      H.h2 3614506223834404582640014491139761496223656995176678669594431606502209524866
           9595133584271464453297754520156585386191109122782050679299300687731660098317 =
        1231064313639024572235008905753782844695983133692625071660986898790084149356 :=
  Iff.rfl

/-! ## The pool's first deposit: a vector for the three-input hash

`CsvVector` computes tree roots, so it exercises `H.h2` only. Nothing in `Holds` ties `H.h3` to
the hash the pool uses for a deposit leaf, or to its argument order; that link is assumption S7.
A pool's first leaf can only come from a deposit, because a withdrawal needs a note already in
the tree, and the pool computes a deposit's leaf as
`PoseidonT4.hash([_value, _label, _precommitmentHash])` (`PrivacyPool.sol:98`). All four numbers
are public in the `Deposited` event (`PrivacyPool.sol:106`). The leaf is in the sources (the CSV's
first row); the other three are not, and are read from the chain on the proof side. -/

/-- The pool's first leaf: `_leaf` of the CSV row with `_index` 1. -/
def firstLeaf : F :=
  3614506223834404582640014491139761496223656995176678669594431606502209524866

theorem firstLeaf_eq : csvLeaves.head? = some firstLeaf := rfl

/-- The deposit vector. For the proof side: with `value`, `label`, `precommitment` the fields
`_value`, `_label`, `_precommitmentHash` (reduced mod `r`) of the `Deposited` event whose
`_commitment` is `firstLeaf`, and `H.h3` the copy's three-input Poseidon. The Lean cannot see
that the three numbers are the event's, in this order; the proof side names the transaction, and
the three numbers and their order are tested against that event (`match/REPORT.md`). -/
def DepositVector (value label precommitment : F) : Prop :=
  H.h3 value label precommitment = firstLeaf

/-- The CSV's first five leaves pass the contract's insert checks (non-zero, distinct). -/
theorem csvLeaves_checks : csvLeaves.Nodup ∧ (0 : F) ∉ csvLeaves := by
  decide +kernel

/-! ## SDK fixtures (`sdk/test/unit/sdk.spec.ts`, prover mocked)

Withdrawal fixture `:108-154`: note value 1000, label 3, nullifier 2, secret 4; withdrawal
amount 500; new nullifier 12, new secret 13; context 1; depths 32. The roots and siblings there
(5, 8, [6,7], [9,10]) are placeholders, not a real tree, so only the arithmetic is a vector. -/

def sdkWithdrawWitness : WithdrawWitness := ⟨1000, 3, 2, 4, 12, 13, [], []⟩

/-- The change note of the fixture has value 500 and keeps label 3. -/
theorem sdkWithdraw_change :
    sdkWithdrawWitness.change H 500 = commitment H 500 3 12 13 := by
  simp only [sdkWithdrawWitness, WithdrawWitness.change]; norm_num

/-- The fixture's amount passes W4's comparison, and its nullifiers pass W5. -/
theorem sdkWithdraw_checks :
    (500 : F).val ≤ sdkWithdrawWitness.existingValue.val ∧
    sdkWithdrawWitness.newNullifier ≠ sdkWithdrawWitness.existingNullifier := by
  decide +kernel

/-- Commitment fixture `:49-75`: `{value: 1, label: 2, nullifier: 3, secret: 4}`. Its public
values are accepted by the ideal relation, for any hash. -/
theorem sdkCommitment_ideal :
    IdealC H ⟨commitment H 1 2 3 4, nullifierHash H 3, 1, 2⟩ ⟨3, 4⟩ :=
  ⟨rfl, rfl⟩

/-! ## Context vector (keccak, not modelled)

`sdk/test/unit/crypto.spec.ts:105-121`: `calculateContext` with processooor
`0xa513E6E4b8f2a923D98304ec87F64353C4D5C853`, data = three words (address
`0x70997970C51812dc3A010C7d01b50e0d17dc79C8`, address `0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266`,
uint 50000), scope `0x0555c5fdc167f1f1519c1b21a690de24d9be5ff0bde19447a5f28958d9256e50`, gives
context `0x266f59df0823b7efe6821eba38eb5de1177c6366a214b59f12154cd16079965a`. The contract computes
the same value at `PrivacyPool.sol:48`. A usable public `context` signal for a withdrawal test. -/

def sdkContext : F := 0x266f59df0823b7efe6821eba38eb5de1177c6366a214b59f12154cd16079965a

end PPStatement
