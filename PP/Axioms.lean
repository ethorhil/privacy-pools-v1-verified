import PP.Basic
import PP.Circuit.Commitment
import PP.Circuit.MerkleTree
import PP.Circuit.Withdraw
import PP.Determined
import PP.Main
import PP.Top.Commitment
import PP.Vectors
import PP.Mutants.MerkleNoDepth
import PP.Top.Path
import PP.Top.WithdrawFlat
import PP.Top.Withdraw
import PP.Top.Main
import PP.Top.ExportEq
import PP.Top.Conservation

/-! Every theorem the result rests on is listed here with a `#print axioms` line.
`tools/check-proof.py` reads this file's output. -/

#print axioms PP.gate_smoke

-- CommitmentHasher: local theorems
#print axioms PP.Commitment.soundness
#print axioms PP.Commitment.completeness
#print axioms PP.Commitment.circuit

-- LeanIMTInclusionProof: local theorems
#print axioms PP.MerkleTree.soundness
#print axioms PP.MerkleTree.completeness
#print axioms PP.MerkleTree.circuit

-- Withdraw: local theorems
#print axioms PP.Withdraw.soundness
#print axioms PP.Withdraw.completeness

-- No under-constraint: outputs are determined by the inputs
#print axioms PP.Commitment.outputs_determined
#print axioms PP.Withdraw.outputs_determined

-- Top theorem instantiation: the field identity it rests on
#print axioms PP.Main.field_eq
-- Rule 2: the path function. It prints Classical.choice from instance proof terms, not from a
-- choice; computability is shown by PP.Main.pathOf_computes (kernel evaluation).
#print axioms PP.Main.pathOf
#print axioms PP.Main.pathOf_computes

-- The commitment circuit against the statement
#print axioms PP.Top.commitment_sound
#print axioms PP.Top.commitment_complete

-- Mainnet state-tree vectors with H = the copied Poseidon
#print axioms PP.Vectors.csvVector_two
#print axioms PP.Vectors.csvVector_three
#print axioms PP.Vectors.csvVector_four
#print axioms PP.Vectors.csvVector_five
-- The pool's first deposit, H.h3 = the copied three-input Poseidon
#print axioms PP.Vectors.depositVector

-- Mutant w4: LeanIMT without its depth check still gives the root equation
#print axioms PP.Mutants.MerkleNoDepth.soundness

-- Building blocks of the top theorem (Withdraw, LeanIMT)
#print axioms PP.Withdraw.circuit
#print axioms PP.Top.WithdrawFlat.flat_sound
#print axioms PP.Top.WithdrawFlat.flat_complete
#print axioms PP.Top.Path.climb_pathOf
#print axioms PP.Top.Path.inputs_of_path
#print axioms PP.Top.Path.honest_inputs

-- The withdrawal circuit against the statement, and the top theorem
#print axioms PP.Top.withdraw_sound
#print axioms PP.Top.withdraw_complete
-- D2 of the statement: completeness for every depth an honest caller may pass
#print axioms PP.Top.withdraw_complete_any_depth
-- The top theorem: Holds H (WAcceptsOf Sat pathOf) CAccepts
#print axioms PP.Top.top

-- The theorem's constraints and outputs are the exported ones
#print axioms PP.Top.ExportEq.commitment_ops
#print axioms PP.Top.ExportEq.commitment_outputs
#print axioms PP.Top.ExportEq.withdraw_ops
#print axioms PP.Top.ExportEq.withdraw_outputs

-- Conservation (PPStatement/Conservation*.lean) applied to the copies via PP.Top.top
#print axioms PP.Top.conservation_global
#print axioms PP.Top.conservation_perDeposit
