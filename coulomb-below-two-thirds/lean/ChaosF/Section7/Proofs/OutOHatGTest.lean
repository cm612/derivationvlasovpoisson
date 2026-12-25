module

public import ChaosF.Section7.Proofs.OutOHatGApply
public import ChaosF.Section7.Proofs.HatTestsPairWeights
public import ChaosF.Section7.Proofs.OutOGMean
public import ChaosF.Section7.Proofs.ArrRepeatSwap
public import ChaosF.Section7.Proofs.ArrRepeatPoint

/-! # Both orientations of the suffix weight -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory

theorem out_o_hat_gtest (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a) (j : Fin 3) (hj : j ≠ 2) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      (∀ z i k, Ww F L false Z y κ z (Icc L.I.b L.T') i k =
        Ww F L false Z y κ z (Icc L.I.b L.T') k i) ∧
      ∃ G J, arr_RepGrid L.nn G J ∧
        out_o_hat_GEvent F L false (out_o_GH F L false j G J) Z y κ A (charge L.nn / scTau L.nn) S := by
  obtain ⟨B,hB,n,hmean⟩ := out_o_GH_mean P hP Bs T pad Cf cf
  obtain ⟨C,hC,m,n₁,ht⟩ := out_o_hat_gevent P hP Bs T pad Cf cf κ a B χ hχ hB hκ ha
  intro Cl ml Ct mt
  refine ⟨C,1,hC,one_pos,m,n+n₁+3,?_⟩
  intro F N L hn h hok
  obtain ⟨G,J,hg⟩ := arr_rep_grid N (by omega)
  obtain ⟨hmass,hm⟩ := hmean F N L false (by omega) h ⟨_,hok.1⟩ G J hg j hj
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0 < charge N/scTau N := div_pos (inv_pos.mpr hn') (Real.rpow_pos_of_pos hn' _)
  refine arr_hat_mono (ht F N L (by omega) h ⟨_,hok⟩ _ _ hmass hs hm) ?_
  intro Zh ξ hv Z S₀ _ _
  obtain ⟨O,hO,he⟩ := hv
  refine ⟨O,hO,fun S hS => ⟨?_,G,J,hg,he S fun _ hi => (Finset.mem_sdiff.mp (hS hi)).2⟩⟩
  intro z i k
  unfold Ww
  exact if_congr (hat_tests_fine_symm L χ Zh Z κ z i k _) rfl rfl

end ChaosF.Proofs
