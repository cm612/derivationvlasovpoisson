module

public import RieszChaos.ProofsB.Cut.CutMicroEnd

@[expose] public section
namespace RieszChaos.ProofsB

open S11

noncomputable def cut_asm_gain_scale (r : ScalesRow) (N : ℕ) : ℝ :=
  if (r.d : ℝ) = 0 then transcostHscale r N else (N : ℝ)^(-(1:ℝ)/12500)

set_option maxHeartbeats 500000 in
/-- The first moment scale from E6a is small enough after one division by
(h), including the Coulomb (h^{-1/2}) normalization. -/
theorem cut_asm_pair_gain (r : ScalesRow) (hr : IsSignScaleRow r) {N : ℕ} (hN : 1 ≤ N) :
    cut_pair_scale r N / signH r N ≤ 3*cut_asm_gain_scale r N := by
  let x := (N : ℝ)
  have hx : 1 ≤ x := by change (1:ℝ) ≤ N; exact_mod_cast hN
  have hp : 0 < x := zero_lt_one.trans_le hx
  unfold cut_pair_scale
  dsimp only
  rw [add_div,add_div, mul_assoc (Real.sqrt x) _ _]
  have hh : signH r N ≠ 0 := (signH_pos r hN).ne'
  have hc : signH r N * signRstar r N ^ (1+(r.d:ℝ)) / signH r N =
      signRstar r N ^ (1+(r.d:ℝ)) := by field_simp
  rw [mul_div_assoc (Real.sqrt x),hc, Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  unfold signH signRstar lengthScale
  change ((x^(-(r.h:ℝ)))^(1/2:ℝ)*(x^(-(r.Rstar:ℝ)))^(r.d:ℝ))/x^(-(r.h:ℝ)) +
    x^(1/2:ℝ)*(x^(-(r.Rstar:ℝ)))^(1+(r.d:ℝ)) +
    (x*(x^(-(r.Rstar:ℝ)))^(2+(r.d:ℝ)))/x^(-(r.h:ℝ)) ≤ _
  rw [← Real.rpow_one x]
  simp_rw [← Real.rpow_mul hp.le,← Real.rpow_add hp,← Real.rpow_sub hp]
  have h₁ : x^(-(r.h:ℝ)*(1/2:ℝ)+ -(r.Rstar:ℝ)*(r.d:ℝ) - -(r.h:ℝ)) ≤
      cut_asm_gain_scale r N := by
    rcases hr with rfl | rfl
    · norm_num [cut_asm_gain_scale,scalesRowSubcritical]
      apply Real.rpow_le_rpow_of_exponent_le hx
      norm_num
    · norm_num [cut_asm_gain_scale,transcostHscale,signH,lengthScale,scalesRowCoulomb]
      rw [← Real.rpow_mul hp.le]
      apply Real.rpow_le_rpow_of_exponent_le hx
      norm_num
  have h₂ : x^((1/2:ℝ)+ -(r.Rstar:ℝ)*(1+(r.d:ℝ))) ≤ cut_asm_gain_scale r N := by
    rcases hr with rfl | rfl
    · norm_num [cut_asm_gain_scale,scalesRowSubcritical]
      apply Real.rpow_le_rpow_of_exponent_le hx
      norm_num
    · norm_num [cut_asm_gain_scale,transcostHscale,signH,lengthScale,scalesRowCoulomb]
      rw [← Real.rpow_mul hp.le]
      apply Real.rpow_le_rpow_of_exponent_le hx
      norm_num
  have h₃ : x^(1 + -(r.Rstar:ℝ)*(2+(r.d:ℝ)) - -(r.h:ℝ)) ≤ cut_asm_gain_scale r N := by
    rcases hr with rfl | rfl
    · norm_num [cut_asm_gain_scale,scalesRowSubcritical]
      apply Real.rpow_le_rpow_of_exponent_le hx
      norm_num
    · norm_num [cut_asm_gain_scale,transcostHscale,signH,lengthScale,scalesRowCoulomb]
      rw [← Real.rpow_mul hp.le]
      apply Real.rpow_le_rpow_of_exponent_le hx
      norm_num
  simp only [one_mul]
  linarith only [h₁,h₂,h₃]

end RieszChaos.ProofsB
