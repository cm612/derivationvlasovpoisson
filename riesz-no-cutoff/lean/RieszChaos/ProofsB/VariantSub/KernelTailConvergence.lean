module

public import RieszChaos.ProofsB.InfoData.VariantForceRow

/-! # Uniform exterior kernel error for the subcritical variant -/

@[expose] public section
namespace RieszChaos.ProofsB

theorem variant_kernel_tail_error {α ρ : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1 ≤ α) (ha₂ : α ≤ 2)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (z : Pos) (hz : 1 ≤ ‖z‖) :
    ‖variantKernel α ρ χ z-rieszKernel 2 z‖ ≤ 2-α := by
  let R := ‖z‖
  have hR : 0<R := zero_lt_one.trans_le hz
  have hn : z≠0 := norm_pos_iff.mp hR
  have hK : variantKernel α ρ χ z=rieszKernel α z := by
    rcases hρ.eq_or_lt with hr|hr
    · simp [←hr]
    · rw [variantKernel_of_pos hr,hχ.eq_one _ ((le_div_iff₀ hr).2 (by linarith)),one_smul]
  let U := (2-α)*Real.log R
  have hU : 0≤U := mul_nonneg (sub_nonneg.mpr ha₂) (Real.log_nonneg hz)
  have hE : Real.exp (-U) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hU)
  have hRatio : rieszKernel 2 z=Real.exp (-U) • rieszKernel α z := by
    rw [rieszKernel_of_ne_zero 2 hn,rieszKernel_of_ne_zero α hn,smul_smul]
    change (R^(-(1+2):ℝ)) • z=(Real.exp (-U)*R^(-(1+α))) • z
    congr 1
    rw [Real.rpow_def_of_pos hR,Real.rpow_def_of_pos hR,←Real.exp_add]
    congr 1
    dsimp [U]; ring
  rw [hK,hRatio]
  conv_lhs => congr; lhs; rw [←one_smul ℝ (rieszKernel α z)]
  rw [←sub_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hE),norm_rieszKernel α hn]
  have hExp : 1-Real.exp (-U)≤U := by linarith [Real.add_one_le_exp (-U)]
  have hPow : R^(-α)≤R⁻¹ := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
  calc
    _ ≤ U*R^(-α) := mul_le_mul_of_nonneg_right hExp (Real.rpow_nonneg hR.le _)
    _ ≤ U*R⁻¹ := mul_le_mul_of_nonneg_left hPow hU
    _ = (2-α)*(Real.log R/R) := by dsimp [U]; rw [div_eq_mul_inv,mul_assoc]
    _ ≤ (2-α)*1 := mul_le_mul_of_nonneg_left
      ((div_le_one hR).2 (Real.log_le_sub_one_of_pos hR |>.trans (by linarith))) (sub_nonneg.mpr ha₂)
    _ = _ := mul_one _

end RieszChaos.ProofsB
