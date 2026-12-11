import PP.Top.Path
import PP.Top.WithdrawFlat

/-!
# Top theorem, withdrawal part: `WithdrawSound`, `WithdrawCompleteAnyDepth`, `WithdrawComplete`

Against the statement in `statement/`, like `PP/Main.lean`, for the
instantiation there (`H`, `Sat`, `pathOf`).

- Soundness: an accepted pair comes from inputs `i` with `Sat pub i`; the flat constraints give
  the circuit's `Spec` (`PP.Top.WithdrawFlat.flat_sound`), and `PP.Top.Path.climb_pathOf` turns
  the template's root into `climb` along `pathOf`. W4's integer inequality comes from the two
  range checks: `(v - x).val + x.val < 2^129 < p`, so the field sum `(v - x) + x = v` does not
  wrap.
- Completeness (every depth from the true one up to 32): `PP.Top.Path.honest_inputs` gives each
  tree's 32 siblings and index; the circuit's `ProverAssumptions` hold, and
  `PP.Top.WithdrawFlat.flat_complete` gives a satisfying environment, whose outputs `flat_sound`
  fixes. `WithdrawComplete` follows by the statement's `WithdrawCompleteAnyDepth.toComplete`.
-/

namespace PP.Top

open Specs.Poseidon (BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)
open PP.Main (H pathOf Sat)
open PPStatement (climb)
open PP.Main.Withdraw (inputVars ops outputVars)

/-- The two range checks give the integer inequality of W4. -/
theorem withdrawn_le (v x : PP.Main.F) (h1 : (v - x).val < 2^128) (h2 : x.val < 2^128) :
    x.val ≤ v.val := by
  have hp : (2:ℕ)^128 + 2^128 < BN254_PRIME := by
    unfold BN254_PRIME BN254.scalarFieldSize; norm_num
  have hlt : (v - x).val + x.val < BN254_PRIME := by omega
  have h := ZMod.val_add_of_lt hlt
  rw [sub_add_cancel] at h
  omega

/-- The honest amounts pass the first range check. -/
theorem sub_val_lt (v x : PP.Main.F) (hv : v.val < 2^128) (hx : x.val ≤ v.val) :
    (v - x).val < 2^128 := by
  rw [ZMod.val_sub hx]; omega

/-- `Sat` gives the circuit's `Spec` on the public signals and the private inputs. -/
theorem spec_of_sat (pub : PPStatement.WithdrawPublic) (l v n s n' s' : PP.Main.F)
    (sS : List PP.Main.F) (iS : PP.Main.F) (sA : List PP.Main.F) (iA : PP.Main.F)
    (h : Sat pub ⟨l, v, n, s, n', s', sS, iS, sA, iA⟩) :
    ∃ sibS sibA : Vector PP.Main.F 32, sibS.toList = sS ∧ sibA.toList = sA ∧
      PP.Withdraw.Spec 32
        ⟨pub.withdrawnValue, pub.stateRoot, pub.stateTreeDepth, pub.ASPRoot, pub.ASPTreeDepth,
          pub.context, l, v, n, s, n', s', sibS, iS, sibA, iA⟩
        ⟨pub.newCommitmentHash, pub.existingNullifierHash⟩ := by
  obtain ⟨env, hc, hin, hout⟩ := h
  have hs := PP.Top.WithdrawFlat.flat_sound env hc
  generalize eval env inputVars = e at hs hin
  generalize eval env outputVars = o at hs hout
  subst hout
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hin
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14 h16
  exact ⟨e13, e15, h13, h15, hs⟩

theorem withdraw_sound :
    PPStatement.WithdrawSound PP.Main.H (PPStatement.WAcceptsOf PP.Main.Sat PP.Main.pathOf) := by
  have key : ∀ pub w, PPStatement.WAcceptsOf PP.Main.Sat PP.Main.pathOf pub w →
      climb H.h2 (w.spent H) w.statePath = pub.stateRoot ∧
      climb H.h2 w.label w.aspPath = pub.ASPRoot ∧
      pub.existingNullifierHash = PPStatement.nullifierHash H w.existingNullifier ∧
      (pub.withdrawnValue.val ≤ w.existingValue.val ∧
        pub.newCommitmentHash = w.change H pub.withdrawnValue) ∧
      w.newNullifier ≠ w.existingNullifier := by
    rintro pub _ ⟨⟨l, v, n, s, n', s', sS, iS, sA, iA⟩, hsat, rfl⟩
    obtain ⟨sibS, sibA, hS, hA, hs⟩ := spec_of_sat pub l v n s n' s' sS iS sA iA hsat
    subst hS hA
    obtain ⟨hnull, ⟨-, hrootS, -⟩, ⟨-, hrootA, -⟩, hr1, hr2, hne, hnew⟩ := hs
    refine ⟨?_, ?_, hnull, ⟨withdrawn_le _ _ hr1 hr2, hnew⟩, fun h => hne h.symm⟩
    · exact (PP.Top.Path.climb_pathOf sibS iS pub.stateTreeDepth
        (PP.Withdraw.commitmentOf v l n s)).trans hrootS.symm
    · exact (PP.Top.Path.climb_pathOf sibA iA pub.ASPTreeDepth l).trans hrootA.symm
  exact ⟨fun pub w h => (key pub w h).1, fun pub w h => (key pub w h).2.1,
    fun pub w h => (key pub w h).2.2.1, fun pub w h => (key pub w h).2.2.2.1,
    fun pub w h => (key pub w h).2.2.2.2⟩

theorem withdraw_complete_any_depth :
    PPStatement.WithdrawCompleteAnyDepth PP.Main.H
      (PPStatement.WAcceptsOf PP.Main.Sat PP.Main.pathOf) := by
  intro S A R RA v l n s n' s' x ctx dS dA hS hA hc hl zS zA hv hx hn _ _ _ _ _ hdS1 hdS2
    hdA1 hdA2
  obtain ⟨sibS, idxS, hidxS, hrootS, -⟩ :=
    PP.Top.Path.honest_inputs S (PPStatement.commitment H v l n s) R hS hc zS (by omega)
  obtain ⟨sibA, idxA, hidxA, hrootA, -⟩ :=
    PP.Top.Path.honest_inputs A l RA hA hl zA (by omega)
  have hdS : dS.val ≤ 32 := hdS2
  have hdA : dA.val ≤ 32 := hdA2
  let i : PP.Withdraw.Inputs 32 PP.Main.F :=
    ⟨x, R, dS, RA, dA, ctx, l, v, n, s, n', s', sibS, idxS, sibA, idxA⟩
  have hpa : PP.Withdraw.ProverAssumptions 32 i :=
    ⟨⟨hidxS, hdS, by norm_num⟩, hrootS.symm, ⟨hidxA, hdA, by norm_num⟩, hrootA.symm,
      sub_val_lt v x hv hx, lt_of_le_of_lt hx hv, fun h => hn h.symm⟩
  obtain ⟨env, henv, hin⟩ := PP.Top.WithdrawFlat.flat_complete i hpa
  refine ⟨_, _, ⟨l, v, n, s, n', s', sibS.toList, idxS, sibA.toList, idxA⟩, ⟨env, henv, ?_⟩, rfl⟩
  have hs := PP.Top.WithdrawFlat.flat_sound env henv
  generalize eval env inputVars = e at hs hin ⊢
  subst hin
  generalize eval env outputVars = o at hs ⊢
  obtain ⟨c, nh⟩ := o
  obtain ⟨h1, -, -, -, -, -, h7⟩ := hs
  simp only at h1 h7
  subst h1 h7
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem withdraw_complete :
    PPStatement.WithdrawComplete PP.Main.H (PPStatement.WAcceptsOf PP.Main.Sat PP.Main.pathOf) :=
  PPStatement.WithdrawCompleteAnyDepth.toComplete withdraw_complete_any_depth

end PP.Top
