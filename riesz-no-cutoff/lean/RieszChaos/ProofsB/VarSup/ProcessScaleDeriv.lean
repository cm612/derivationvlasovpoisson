module

public import RieszChaos.Proofs.RegKernel1

@[expose] public section

open Filter Set
open scoped Topology

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Rescaling the unit cutoff gives the kernel at any positive cutoff radius. -/
private theorem varSup_scale_kernel {α : ℝ} {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) :
    regularisedKernel α χ R =
      fun x : Pos => R ^ (-α) • regularisedKernel α χ 1 (R⁻¹ • x) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, regularisedKernel_zero]
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hx' : R⁻¹ • x ≠ 0 := smul_ne_zero hRi.ne' hx
  have hnorm : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRi, div_eq_mul_inv, mul_comm]
  have hpow : R ^ (-α) * R⁻¹ ^ (-(1 + α)) * R⁻¹ = 1 := by
    rw [Real.rpow_neg_eq_inv_rpow R⁻¹ (1 + α), inv_inv, ← Real.rpow_neg_one R,
      ← Real.rpow_add hR, ← Real.rpow_add hR]
    rw [show -α + (1 + α) + (-1) = 0 by ring, Real.rpow_zero]
  have hK : rieszKernel α x = R ^ (-α) • rieszKernel α (R⁻¹ • x) := by
    rw [rieszKernel_of_ne_zero α hx, rieszKernel_of_ne_zero α hx', norm_smul,
      Real.norm_eq_abs, abs_of_pos hRi, Real.mul_rpow hRi.le (norm_nonneg x)]
    simp only [smul_smul]
    congr 1
    calc
      _ = (R ^ (-α) * R⁻¹ ^ (-(1 + α)) * R⁻¹) * ‖x‖ ^ (-(1 + α)) := by
        rw [hpow, one_mul]
      _ = _ := by ring
  rw [regularisedKernel_of_pos hR, regularisedKernel_of_pos zero_lt_one, hnorm, div_one, hK]
  exact smul_comm (1 - χ (‖x‖ / R)) (R ^ (-α)) _

/-- All positive cutoff radii share the same pointwise derivative majorant. -/
theorem varSup_scale_deriv {α : ℝ} (h1 : 1 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x : Pos,
      ‖fderiv ℝ (regularisedKernel α χ R) x‖ ≤ C * ‖rieszKernel (α + 1) x‖ := by
  obtain ⟨D, hD, hDerr⟩ := rk_regKernel_fderiv_bound h1 hχ zero_lt_one
  let C := max (D * (2 : ℝ) ^ (α + 1)) (2 + α)
  refine ⟨C, le_max_of_le_left (by positivity), fun R hR x => ?_⟩
  by_cases hx : x = 0
  · subst x
    have heq : regularisedKernel α χ R =ᶠ[𝓝 (0 : Pos)] fun _ => (0 : Pos) := by
      have hopen : {y : Pos | ‖y‖ < R} ∈ 𝓝 (0 : Pos) :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hR)
      filter_upwards [hopen] with y hy
      exact regularisedKernel_eq_zero_of_norm_le hχ hR hy.le
    rw [heq.fderiv_eq]
    simp [rieszKernel_zero]
  rw [norm_rieszKernel _ hx]
  by_cases hsmall : ‖x‖ ≤ 2 * R
  · let A : Pos →L[ℝ] Pos := R⁻¹ • ContinuousLinearMap.id ℝ Pos
    have hA : HasFDerivAt (fun y : Pos => R⁻¹ • y) A x := A.hasFDerivAt
    have hK : DifferentiableAt ℝ (regularisedKernel α χ 1) (R⁻¹ • x) :=
      (rk_regKernel_contDiffAt h1 hχ zero_lt_one _).differentiableAt (by norm_num)
    have hd : HasFDerivAt (fun y : Pos => R ^ (-α) • regularisedKernel α χ 1 (R⁻¹ • y))
        (R ^ (-α) • ((fderiv ℝ (regularisedKernel α χ 1) (R⁻¹ • x)).comp A)) x :=
      (hK.hasFDerivAt.comp x hA).const_smul (R ^ (-α))
    have hscale : ‖fderiv ℝ (regularisedKernel α χ R) x‖ ≤ D * R ^ (-(α + 1)) := by
      rw [varSup_scale_kernel hR, hd.fderiv, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hR.le _)]
      have hAnorm : ‖A‖ ≤ R⁻¹ := by
        rw [show A = R⁻¹ • ContinuousLinearMap.id ℝ Pos from rfl, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
        exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hR.le)).trans_eq
          (mul_one _)
      calc
        _ ≤ R ^ (-α) * (‖fderiv ℝ (regularisedKernel α χ 1) (R⁻¹ • x)‖ * ‖A‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ R ^ (-α) * (D * R⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hDerr _) hAnorm (norm_nonneg _) hD) (by positivity)
        _ = _ := by
          rw [← Real.rpow_neg_one R, show -(α + 1) = -α + (-1) by ring, Real.rpow_add hR]
          ring
    have hsmallPow : R ^ (-(α + 1)) ≤ (2 : ℝ) ^ (α + 1) * ‖x‖ ^ (-(α + 1)) := by
      have hstep := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) hsmall
        (show -(α + 1) ≤ 0 by linarith)
      have h := mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (α + 1))
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le, ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul] at h
      exact h
    calc
      _ ≤ D * R ^ (-(α + 1)) := hscale
      _ ≤ D * ((2 : ℝ) ^ (α + 1) * ‖x‖ ^ (-(α + 1))) := mul_le_mul_of_nonneg_left hsmallPow hD
      _ = (D * (2 : ℝ) ^ (α + 1)) * ‖x‖ ^ (-(α + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have heq : regularisedKernel α χ R =ᶠ[𝓝 x] rieszKernel α := by
      have hopen : {y : Pos | 2 * R < ‖y‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hsmall)
      filter_upwards [hopen] with y hy
      exact rk_regKernel_eq_riesz_of_two_mul_le hχ hR hy.le
    rw [heq.fderiv_eq]
    refine (norm_fderiv_rieszKernel_le h1 hx).trans ?_
    rw [add_comm 1 α]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end RieszChaos.ProofsB
