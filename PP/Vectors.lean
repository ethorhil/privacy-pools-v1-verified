import PP.Main

/-!
# The mainnet state-tree vectors, with `H` = the copied Poseidon

`PPStatement.CsvVector H k` (statement `Vectors.lean`) says the LeanIMT root of the first `k`
leaves of the pool's mainnet state-tree dump is the recorded root. With `H = PP.Main.H`, the
Poseidon functions the copy computes, vectors 2 to 5 are proved here by kernel evaluation
(`decide +kernel`: the kernel reduces both sides; no `native_decide`, no extra axiom). Vector 1
needs no hash (`PPStatement.csvVector_one`).

What this supports: statement assumption S7, that the copy's two-input Poseidon is the function
the contracts and the pool's tree used (4 data points, from the deployed system), and with
`depositVector` the same for the three-input Poseidon (1 data point).
-/

namespace PP.Vectors

open PPStatement

theorem csvVector_two : CsvVector PP.Main.H 2 := by unfold CsvVector; decide +kernel
theorem csvVector_three : CsvVector PP.Main.H 3 := by unfold CsvVector; decide +kernel
theorem csvVector_four : CsvVector PP.Main.H 4 := by unfold CsvVector; decide +kernel
theorem csvVector_five : CsvVector PP.Main.H 5 := by unfold CsvVector; decide +kernel

/-- The pool's first deposit, with `H.h3` the copy's three-input Poseidon. The three
numbers are `_value`, `_label`, `_precommitmentHash` of the `Deposited` event in transaction
`0x55693706fddd4130a3b07fefa274c0b7730281c37e48725aa6aa8e1b7dca4948`, read from the chain
(`match/REPORT.md`, "The pool's first deposit"). That they are that event's fields, in this
order, is tested there, not proved; the Lean checks only the hash. -/
theorem depositVector :
    DepositVector PP.Main.H 100000000000000000
      17257527664226596860182647181834562990452572441828453844295388934492155844989
      11889966692262134972020329083932930476037458625636296518791906393061996740476 := by
  unfold DepositVector; decide +kernel

end PP.Vectors
