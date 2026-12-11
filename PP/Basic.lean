-- Smoke test: a trivial theorem, so the axiom check has one line whose answer is known.
namespace PP

theorem gate_smoke : (1 : Nat) + 1 = 2 := rfl

end PP
