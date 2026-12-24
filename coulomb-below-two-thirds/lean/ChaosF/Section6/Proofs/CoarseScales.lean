module
public import ChaosF.Section6.Proofs.CoarseRowMoments

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarse_scale_bounds (N : ℕ) (hN : 2 ≤ N) :
    0 < scRf N ∧ scRf N ≤ 1 ∧ 0 < scTau N ∧ scTau N ≤ 1 ∧
    scRf N ≤ 4*scYf N ∧ scRf N ≤ 4*scYv N ∧
    (N:ℝ)*charge N = 1 ∧
    gz 4 N*scTau N^2 ≤ 1 ∧
    gz 3 N*scTau N^2*scYf N/scRf N ≤ 1 ∧
    gz 3 N*scTau N^2*(scYv N*scUv N^3)/scRf N ≤ 1 ∧
    gz 16 N*scTau N^2*gg N^3 ≤ 1 ∧
    1 ≤ logScale N ∧ Real.logb 2 (1/scRf N) ≤ 2*logScale N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) hN)
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) hN)
  have hn2 : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR1 := (od_scRf_bounds (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) hN)).2
  have hpow (a : ℝ) (ha : a ≤ 0) : (N:ℝ)^a ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hn1 ha).trans_eq (Real.rpow_zero _)
  have hτ1 : scTau N ≤ 1 := hpow _ (by norm_num [scTau,powScale,eta])
  have hY : scRf N ≤ scYf N := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hYv : scRf N ≤ scYv N := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  refine ⟨hR,hR1,hτ,hτ1,by linarith [hY,hR],by linarith [hYv,hR],?_,?_,?_,?_,?_,?_,?_⟩
  · unfold charge; field_simp
  · unfold gz scTau powScale
    rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
    exact hpow _ (by norm_num [eta])
  · unfold gz scTau scYf scRf powScale
    rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact hpow _ (by norm_num [eta])
  · unfold gz scTau scYv scUv scRf powScale
    rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact hpow _ (by norm_num [eta])
  · unfold gz gg scTau scRf charge powScale
    rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_sub hn,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
    exact hpow _ (by norm_num [eta])
  · unfold logScale
    have he : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9.le.trans (by norm_num))
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  · unfold Real.logb logScale RepulsiveChaos.logScale scRf powScale
    rw [one_div,Real.log_inv,Real.log_rpow hn]
    have hlog2 : 1/2 < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hn1
    have hlog2N : Real.log N ≤ Real.log (2*N) := Real.log_le_log hn (by linarith)
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    norm_num [eta]
    have hl2 : 0 ≤ Real.log 2 := by linarith
    have hh := mul_le_mul_of_nonneg_right hlog2N hl2
    have hh' := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 2 from hlog2.le) hlogN
    nlinarith

end ChaosF.Proofs
