import PP.Top.Main

/-!
# Conservation, for the copied circuits

The statement's conservation addition (`PPStatement/ConservationProof.lean`, added after the
two circuit statements were frozen) proves `ConservationGlobal` and `ConservationPerDeposit` for
every `WAccepts`, `CAccepts` that satisfy `WithdrawSound` and `CommitmentSound`. Applied here to
the copies, through the top theorem's soundness fields.
-/

namespace PP.Top

theorem conservation_global {Addr : Type} :
    PPStatement.ConservationGlobal (Addr := Addr) PP.Main.H
      (PPStatement.WAcceptsOf PP.Main.Sat PP.Main.pathOf) PP.Main.CAccepts :=
  PPStatement.conservation_global PP.Main.H top.withdrawSound top.commitmentSound

theorem conservation_perDeposit {Addr : Type} :
    PPStatement.ConservationPerDeposit (Addr := Addr) PP.Main.H
      (PPStatement.WAcceptsOf PP.Main.Sat PP.Main.pathOf) PP.Main.CAccepts :=
  PPStatement.conservation_perDeposit PP.Main.H top.withdrawSound top.commitmentSound

end PP.Top
