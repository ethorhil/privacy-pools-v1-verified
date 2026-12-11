import PP.Main
import PP.Export.CommitmentOps
import PP.Export.WithdrawOps

/-!
# The theorem's constraints are the exported constraints

`PP.Main` (what the top theorem quantifies over) and `PP.Export.*Ops` (what the `.r1cs` and
`.wasm` files are compiled from) define the operation lists separately with the same right-hand
side. These `rfl` theorems make that a checked fact, for the operations and for the outputs.
-/

namespace PP.Top.ExportEq

theorem commitment_ops : PP.Main.Commitment.ops = PP.Export.Commitment.ops := rfl
theorem commitment_outputs :
    PP.Export.Commitment.outputExprs =
      [PP.Main.Commitment.outputVars.commitment, PP.Main.Commitment.outputVars.nullifierHash] := rfl

theorem withdraw_ops : PP.Main.Withdraw.ops = PP.Export.Withdraw.ops := rfl
theorem withdraw_outputs :
    PP.Export.Withdraw.outputExprs =
      [PP.Main.Withdraw.outputVars.newCommitmentHash,
        PP.Main.Withdraw.outputVars.existingNullifierHash] := rfl

end PP.Top.ExportEq
