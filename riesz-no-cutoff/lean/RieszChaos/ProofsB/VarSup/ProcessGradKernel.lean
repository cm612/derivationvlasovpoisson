module

public import RieszChaos.ProofsB.MshKernel
public import RieszChaos.Proofs.RegKernel1

/-! # Derivative bound for the shell force (TeX 860–878) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter RieszChaos.Proofs
open scoped Topology

private theorem varSup_grad_kernel_scale {α : ℝ} {χ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    shellRieszKernel α χ r =
      fun x : Pos => r ^ (-α) • shellRieszKernel α χ 1 (r⁻¹ • x) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, shellRieszKernel, rieszKernel_zero]
  have hi : 0 < r⁻¹ := inv_pos.mpr hr
  have hx' : r⁻¹ • x ≠ 0 := smul_ne_zero hi.ne' hx
  have hn : ‖r⁻¹ • x‖ = ‖x‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, div_eq_mul_inv, mul_comm]
  have hp : r ^ (-α) * r⁻¹ ^ (-(1 + α)) * r⁻¹ = 1 := by
    rw [Real.rpow_neg_eq_inv_rpow r⁻¹ (1 + α), inv_inv, ← Real.rpow_neg_one r,
      ← Real.rpow_add hr, ← Real.rpow_add hr]
    rw [show -α + (1 + α) + (-1) = 0 by ring, Real.rpow_zero]
  have hk : rieszKernel α x = r ^ (-α) • rieszKernel α (r⁻¹ • x) := by
    rw [rieszKernel_of_ne_zero α hx, rieszKernel_of_ne_zero α hx', norm_smul,
      Real.norm_eq_abs, abs_of_pos hi, Real.mul_rpow hi.le (norm_nonneg x)]
    simp only [smul_smul]
    congr 1
    calc
      _ = (r ^ (-α) * r⁻¹ ^ (-(1 + α)) * r⁻¹) * ‖x‖ ^ (-(1 + α)) := by
        rw [hp, one_mul]
      _ = _ := by ring
  simp only [shellRieszKernel, hr, zero_lt_one, ite_true, hn, div_one]
  rw [show 2 * (‖x‖ / r) = 2 * ‖x‖ / r by ring]
  nth_rw 1 [hk]
  exact smul_comm _ _ _

/-- Differentiation of the shell force costs one inverse power of the
radius, and the derivative vanishes outside the shell's outer radius. -/
theorem varSup_grad_kernel {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      Differentiable ℝ (shellRieszKernel α χ r) ∧
      ∀ x : Pos, ‖fderiv ℝ (shellRieszKernel α χ r) x‖ ≤
        C * r ^ (-1-α) * (if ‖x‖ ≤ 2*r then 1 else 0) := by
  have hd (r : ℝ) (hr : 0 < r) : Differentiable ℝ (regularisedKernel α χ r) := by
    intro x
    exact (rk_regKernel_contDiffAt hα.1 hχ hr x).differentiableAt (by norm_num)
  obtain ⟨A, hA, ha⟩ := rk_regKernel_fderiv_bound hα.1 hχ
    (show 0 < (1 : ℝ) / 2 by norm_num)
  obtain ⟨B, hB, hb⟩ := rk_regKernel_fderiv_bound hα.1 hχ zero_lt_one
  have heq (r : ℝ) : shellRieszKernel α χ r =
      fun x => regularisedKernel α χ (r/2) x - regularisedKernel α χ r x :=
    funext (msh_shellRieszKernel_eq_sub α χ r)
  have hdiff (r : ℝ) (hr : 0 < r) : Differentiable ℝ (shellRieszKernel α χ r) := by
    rw [heq]
    exact (hd (r/2) (by positivity)).sub (hd r hr)
  have hunit (x : Pos) : ‖fderiv ℝ (shellRieszKernel α χ 1) x‖ ≤ A + B := by
    have hsub := ((hd (1/2) (by norm_num) x).hasFDerivAt.sub
      (hd 1 zero_lt_one x).hasFDerivAt)
    change HasFDerivAt (fun y => regularisedKernel α χ (1/2) y -
      regularisedKernel α χ 1 y) _ x at hsub
    rw [heq, hsub.fderiv]
    exact (norm_sub_le _ _).trans (add_le_add (ha x) (hb x))
  refine ⟨A + B, add_nonneg hA hB, fun r hr => ⟨hdiff r hr, fun x => ?_⟩⟩
  by_cases hx : ‖x‖ ≤ 2 * r
  · rw [ite_eq_left hx, mul_one]
    let L : Pos →L[ℝ] Pos := r⁻¹ • ContinuousLinearMap.id ℝ Pos
    have hL : HasFDerivAt (fun y : Pos => r⁻¹ • y) L x := L.hasFDerivAt
    have hF : HasFDerivAt (fun y : Pos => r ^ (-α) • shellRieszKernel α χ 1 (r⁻¹ • y))
        (r ^ (-α) • (fderiv ℝ (shellRieszKernel α χ 1) (r⁻¹ • x)).comp L) x :=
      (((hdiff 1 zero_lt_one) (r⁻¹ • x)).hasFDerivAt.comp x hL).const_smul (r ^ (-α))
    have hnL : ‖L‖ ≤ r⁻¹ := by
      change ‖r⁻¹ • ContinuousLinearMap.id ℝ Pos‖ ≤ r⁻¹
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hr.le)).trans_eq
        (mul_one _)
    rw [varSup_grad_kernel_scale hr, hF.fderiv, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    calc
      _ ≤ r ^ (-α) * (‖fderiv ℝ (shellRieszKernel α χ 1) (r⁻¹ • x)‖ * ‖L‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ r ^ (-α) * ((A + B) * r⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hunit _) hnL (norm_nonneg _) (add_nonneg hA hB)) (by positivity)
      _ = _ := by
        rw [← Real.rpow_neg_one r, show (-1-α : ℝ) = -α + (-1) by ring, Real.rpow_add hr]
        ring
  · have hn : shellRieszKernel α χ r =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show 2 * r < ‖x‖ from lt_of_not_ge hx)] with y (hy : 2 * r < ‖y‖)
      rw [msh_shellRieszKernel_eq_sub,
        rk_regKernel_eq_riesz_of_two_mul_le hχ (show 0 < r/2 by positivity) (by linarith),
        rk_regKernel_eq_riesz_of_two_mul_le hχ hr hy.le, sub_self]
    rw [hn.fderiv_eq, ite_eq_right hx]
    simp

end RieszChaos.ProofsB
