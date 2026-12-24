module
public import ChaosF.Section6.Proofs.RestoreCoreRegular
public import ChaosF.Section6.Proofs.RestoreRadialDeriv

public import ChaosF.Setting.Sanity
@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Metric Filter
open scoped Topology

private theorem restore_core_unit_inner_fderiv {ζ : ℝ → ℝ} (hζ : Cutoff ζ)
    (x : Pos) (hx : x ≠ 0) (hb : ‖x‖ < 3/4) :
    ‖fderiv ℝ (coreForce ζ 1) x‖ ≤ 2*(1+‖x‖⁻¹) := by
  have hpos := norm_pos_iff.mpr hx
  have hEq : coreForce ζ 1 =ᶠ[𝓝 x] (fun y : Pos => ‖y‖^(-sigmaStar) • y) := by
    filter_upwards [eventually_ne_nhds hx, continuous_norm.continuousAt.eventually (gt_mem_nhds hb)] with y hy hY
    have hn := norm_pos_iff.mpr hy
    rw [coreForce,if_neg hy,Real.one_rpow,one_mul,div_one,coreProfile,
      hζ.one_of_le _ hn.le hY.le,one_mul,sub_self,zero_mul,add_zero,smul_smul]
    congr 1
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]
    congr 1
    ring
  rw [hEq.fderiv_eq]
  have hs : 0 ≤ sigmaStar ∧ sigmaStar ≤ 1 := by norm_num [sigmaStar,eta]
  have hpow : ‖x‖^(-sigmaStar) ≤ 1+‖x‖⁻¹ := by
    rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]
    have hq : 1 ≤ (‖x‖)⁻¹ := (one_le_inv₀ hpos).2 (by linarith)
    exact (Real.rpow_le_rpow_of_exponent_le hq hs.2).trans (by rw [Real.rpow_one]; linarith)
  have hc : 1+|(-sigmaStar)| ≤ 2 := by rw [abs_neg,abs_of_nonneg hs.1]; linarith [hs.2]
  exact (restore_radial_deriv_norm x hx (-sigmaStar)).trans (mul_le_mul hc hpow (by positivity) (by norm_num))

private theorem restore_core_unit_outer_fderiv {ζ : ℝ → ℝ} (hζ : Cutoff ζ)
    (x : Pos) (hx : 1 < ‖x‖) :
    ‖fderiv ℝ (coreForce ζ 1) x‖ ≤ 4*(‖x‖^3)⁻¹ := by
  have hn : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  have hEq : coreForce ζ 1 =ᶠ[𝓝 x] (fun y : Pos => ‖y‖^(-(3:ℝ)) • y) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    rw [coreForce_eq_kernel hζ one_pos hy.le]
    simp only [CoulombCutoff.coulombKernel,one_mul,Real.rpow_neg (norm_nonneg _),
      show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
  rw [hEq.fderiv_eq]
  exact (restore_radial_deriv_norm x hn (-3)).trans_eq (by
    rw [Real.rpow_neg (norm_nonneg _),show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
    norm_num)

theorem restore_core_unit_fderiv {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Pos, x ≠ 0 →
      ‖fderiv ℝ (coreForce ζ 1) x‖ ≤ C*((max 1 ‖x‖)^3)⁻¹*(1+‖x‖⁻¹) := by
  let K := closedBall (0:Pos) 2 ∩ {x : Pos | (1/2:ℝ) ≤ ‖x‖}
  have hK : IsCompact K := (isCompact_closedBall (0:Pos) 2).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn (fderiv ℝ (coreForce ζ 1)) K := by
    intro x hx
    have hnorm : (1/2:ℝ) ≤ ‖x‖ := hx.2
    have hh : x ≠ 0 := norm_pos_iff.mp (by linarith)
    exact ((restore_core_contDiffAt hζ one_pos hh).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hc
  let C := 4+8*max 0 D
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro x hx
  have hpos := norm_pos_iff.mpr hx
  have hfac : 1 ≤ 1+‖x‖⁻¹ := le_add_of_nonneg_right (by positivity)
  by_cases hsmall : ‖x‖ < 3/4
  · rw [max_eq_left (by linarith : ‖x‖ ≤ 1),one_pow,inv_one,mul_one]
    exact (restore_core_unit_inner_fderiv hζ x hx hsmall).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith [le_max_left 0 D]) (by positivity))
  by_cases hlarge : 2 < ‖x‖
  · rw [max_eq_right (by linarith : 1 ≤ ‖x‖)]
    refine (restore_core_unit_outer_fderiv hζ x (by linarith)).trans ?_
    calc
      _ ≤ C*(‖x‖^3)⁻¹ := mul_le_mul_of_nonneg_right (by unfold C; linarith [le_max_left 0 D]) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hfac
  have hxK : x ∈ K := by
    refine ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using le_of_not_gt hlarge,?_⟩
    change (1/2:ℝ) ≤ ‖x‖
    linarith [le_of_not_gt hsmall]
  have hmax : max 1 ‖x‖ ≤ 2 := max_le (by norm_num) (le_of_not_gt hlarge)
  have hpow : 1/8 ≤ ((max 1 ‖x‖)^3)⁻¹ := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      ((pow_le_pow_left₀ (by positivity) hmax 3).trans_eq (by norm_num))
  calc
    _ ≤ D := hD x hxK
    _ ≤ C/8 := by unfold C; linarith [le_max_right 0 D]
    _ ≤ C*((max 1 ‖x‖)^3)⁻¹ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hpow hC.le
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hfac

end ChaosF.S6
