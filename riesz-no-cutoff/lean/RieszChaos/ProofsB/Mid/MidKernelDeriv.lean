module

public import RieszChaos.Proofs.RegKernel1

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- Exact positive-scale homogeneity of the uncut Riesz kernel. -/
theorem mid_riesz_scale (α r : ℝ) (hr : 0<r) (x : Pos) :
    rieszKernel α (r • x)=r^(-α) • rieszKernel α x := by
  by_cases hx : x=0
  · simp [hx,rieszKernel_zero]
  have hx' : r • x≠0 := smul_ne_zero hr.ne' hx
  rw [rieszKernel_of_ne_zero α hx',rieszKernel_of_ne_zero α hx,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    Real.mul_rpow hr.le (norm_nonneg _)]
  simp only [smul_smul]
  have he : r^(-(1+α))*r=r^(-α) := by
    calc
      _ = r^(-(1+α))*r^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hr]; congr 1; ring
  rw [show r^(-(1+α))*‖x‖^(-(1+α))*r=(r^(-(1+α))*r)*‖x‖^(-(1+α)) by ring,he]

/-- Smooth-cutoff regularisation also has exact scale covariance. -/
theorem mid_regKernel_scale (α : ℝ) (χ : ℝ→ℝ) {r : ℝ} (hr : 0<r) (x : Pos) :
    regularisedKernel α χ r x=r^(-α) • regularisedKernel α χ 1 (r⁻¹ • x) := by
  rw [regularisedKernel_of_pos hr,regularisedKernel_of_pos zero_lt_one,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),div_one,mid_riesz_scale α _ (inv_pos.mpr hr)]
  rw [show r⁻¹*‖x‖=‖x‖/r by ring,Real.inv_rpow hr.le]
  simp only [smul_smul]
  have he : r^(-α)*(1-χ (‖x‖/r))*(r^(-α))⁻¹=1-χ (‖x‖/r) := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hr (-α))]
  rw [←mul_assoc,he]

/-- Uniform scale-normalised derivative of the genuine regularised
kernel. The constant is obtained once from radius 1. -/
theorem mid_regKernel_deriv_scaled {α : ℝ} (hα : 1<α) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ D : ℝ,0≤D ∧ ∀ r : ℝ,0<r→∀ x : Pos,
      ‖fderiv ℝ (regularisedKernel α χ r) x‖≤D*r^(-(1+α)) := by
  obtain ⟨D,hD,H⟩ := rk_regKernel_fderiv_bound hα hχ (R:=1) zero_lt_one
  refine ⟨D,hD,?_⟩
  intro r hr x
  have hK := (rk_regKernel_contDiff hα hχ (R:=1) zero_lt_one).differentiable one_ne_zero
  let S : Pos→L[ℝ] Pos := r⁻¹ • ContinuousLinearMap.id ℝ Pos
  have hder := ((hK (S x)).hasFDerivAt.comp x S.hasFDerivAt).const_smul (r^(-α))
  have he : regularisedKernel α χ r = fun y=>r^(-α) • regularisedKernel α χ 1 (S y) := by
    funext y
    exact mid_regKernel_scale α χ hr y
  rw [he]
  change ‖fderiv ℝ (r^(-α) • (regularisedKernel α χ 1 ∘ ⇑S)) x‖≤_
  rw [hder.fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hS : ‖S‖≤r⁻¹ := by
    unfold S
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (H _) hS (norm_nonneg _) hD)) (by positivity)).trans_eq ?_
  rw [show r^(-α)*(D*r⁻¹)=D*(r^(-α)*r⁻¹) by ring,
    ←Real.rpow_neg_one,←Real.rpow_add hr]
  congr 2
  ring

end RieszChaos.ProofsB
