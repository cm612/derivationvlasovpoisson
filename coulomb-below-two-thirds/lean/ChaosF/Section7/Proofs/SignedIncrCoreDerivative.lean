module

public import ChaosF.Section6.Proofs.RestoreFineDerivative

@[expose] public section
namespace ChaosF.S7
open S6 Filter
open scoped Topology

/-- In the inner core the derivative has the true inverse-`sigmaStar`
singularity, rather than the weaker inverse-radius shell envelope. -/
theorem signed_incr_core_unit_deriv {ζ : ℝ → ℝ} (hζ : Cutoff ζ)
    (x : Pos) (hx : x ≠ 0) (hxR : ‖x‖ < 3/4) :
    ‖fderiv ℝ (coreForce ζ 1) x‖ ≤ 2*‖x‖^(-sigmaStar) := by
  have hEq : coreForce ζ 1 =ᶠ[𝓝 x] (fun y : Pos => ‖y‖^(-sigmaStar) • y) := by
    filter_upwards [eventually_ne_nhds hx,continuous_norm.continuousAt.eventually (gt_mem_nhds hxR)] with y hy hY
    have hn := norm_pos_iff.mpr hy
    rw [coreForce,if_neg hy,Real.one_rpow,one_mul,div_one,coreProfile,
      hζ.one_of_le _ hn.le hY.le,one_mul,sub_self,zero_mul,add_zero,smul_smul]
    congr 1
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]
    congr 1
    ring
  rw [hEq.fderiv_eq]
  have hs : 0 ≤ sigmaStar ∧ sigmaStar ≤ 1 := by norm_num [sigmaStar,eta]
  have hc : 1+|(-sigmaStar)| ≤ 2 := by rw [abs_neg,abs_of_nonneg hs.1]; linarith [hs.2]
  exact (restore_radial_deriv_norm x hx (-sigmaStar)).trans
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (norm_nonneg _) _))

theorem signed_incr_core_inner_deriv {ζ : ℝ → ℝ} (hζ : Cutoff ζ)
    (ε : ℝ) (hε : 0 < ε) (x : Pos) (hx : x ≠ 0) (hxR : ‖x‖ < 3*ε/4) :
    ‖fderiv ℝ (coreForce ζ ε) x‖ ≤
      (2*ε^(-(3:ℝ)))*(‖x‖/ε)^(-sigmaStar) := by
  let S : Pos →L[ℝ] Pos := ε⁻¹ • ContinuousLinearMap.id ℝ Pos
  let y := S x
  have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero hε.ne') hx
  have hyN : ‖y‖=‖x‖/ε := by
    change ‖ε⁻¹ • x‖ = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul]
  have hyR : ‖y‖ < 3/4 := by
    rw [hyN,div_lt_iff₀ hε]
    linarith
  have hS : ‖S‖ ≤ ε⁻¹ := by
    unfold S
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hd := ((restore_core_contDiffAt hζ one_pos hy).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (coreForce ζ ε)
      (ε^(-(2:ℝ)) • ((fderiv ℝ (coreForce ζ 1) y).comp S)) x := by
    have hh := (hd.comp x S.hasFDerivAt).const_smul (ε^(-(2:ℝ)))
    convert hh using 1
    funext u
    exact restore_core_scaling ζ hε u
  rw [hd'.fderiv,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
  calc
    _ ≤ ε^(-(2:ℝ))*(‖fderiv ℝ (coreForce ζ 1) y‖*‖S‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
    _ ≤ ε^(-(2:ℝ))*((2*‖y‖^(-sigmaStar))*ε⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (signed_incr_core_unit_deriv hζ y hy hyR) hS (norm_nonneg _) (by positivity))
        (by positivity)
    _ = _ := by
      rw [hyN,show (-(3:ℝ)) = -(2:ℝ)+(-1:ℝ) by norm_num,Real.rpow_add hε,Real.rpow_neg_one]
      ring

end ChaosF.S7
