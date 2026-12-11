import PP.Top.Withdraw
import PP.Top.Commitment

/-!
# The top theorem

`PP.Main.TopStatement = PPStatement.Holds H (PPStatement.WAcceptsOf Sat pathOf) CAccepts`
(rule 5 of the statement), from the four parts proved in `PP/Top/Withdraw.lean` and
`PP/Top/Commitment.lean`. The answer to D2 of the statement, `WithdrawCompleteAnyDepth`, is
`PP.Top.withdraw_complete_any_depth`.
-/

namespace PP.Top

theorem top : PP.Main.TopStatement :=
  ⟨withdraw_sound, withdraw_complete, commitment_sound, commitment_complete⟩

end PP.Top
