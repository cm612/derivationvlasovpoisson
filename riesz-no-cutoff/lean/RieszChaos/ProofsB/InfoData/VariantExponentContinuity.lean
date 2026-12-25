module
public import RieszChaos.ProofsB.InfoData.VariantEncounterError

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- Exponent perturbations after renormalizing the encounter radius.
On the normalized annulus x≥1/4 the Riesz-vs-Coulomb difference
has a universal integrable x^(-3/2) envelope times 2-alpha. -/
theorem w1_variant_power_difference {x d : ℝ}
    (hx : 1/4≤x) (hd : 0≤d) (hd' : d≤1/4) :
    |x^d-1| *x^(-(2:ℝ))≤16*d*x^(-(3/2:ℝ)) := by
  have hx0 : 0<x := by linarith
  have hpos : 0<x^d := Real.rpow_pos_of_pos hx0 _
  by_cases h : 1≤x
  · have hlog : 0≤Real.log x := Real.log_nonneg h
    have hlog' : Real.log x≤4*x^(1/4:ℝ) := by
      have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1/4:ℝ))
      rw [Real.log_rpow hx0] at H
      linarith
    have hbase : x^d-1≤d*Real.log x*x^d := by
      have H := Real.add_one_le_exp (-(d*Real.log x))
      have H' := mul_le_mul_of_nonneg_right H hpos.le
      rw [Real.exp_neg,mul_comm d (Real.log x),←Real.rpow_def_of_pos hx0] at H'
      rw [inv_mul_cancel₀ hpos.ne'] at H'
      nlinarith
    have hpow : x^d≤x^(1/4:ℝ) := Real.rpow_le_rpow_of_exponent_le h hd'
    have h₁ : x^d-1≤4*d*x^(1/2:ℝ) := by
      calc
        _≤d*Real.log x*x^d := hbase
        _≤(d*(4*x^(1/4:ℝ)))*x^(1/4:ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog' hd) hpow hpos.le (by positivity)
        _=_ := by rw [show (1/2:ℝ)=1/4+1/4 by norm_num,Real.rpow_add hx0]; ring
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow h hd))]
    calc
      _≤(4*d*x^(1/2:ℝ))*x^(-(2:ℝ)) := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hx0.le _)
      _=4*d*x^(-(3/2:ℝ)) := by rw [mul_assoc,←Real.rpow_add hx0]; norm_num
      _≤_ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)
  · have hx1 : x≤1 := le_of_not_ge h
    have hlog := Real.log_nonpos hx0.le hx1
    have hlog' : -Real.log x≤4 := by
      have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
      rw [Real.log_inv] at H
      have H' : x⁻¹≤4 := by rw [inv_le_comm₀ hx0 (by norm_num)]; norm_num; exact hx
      linarith
    have H := Real.add_one_le_exp (d*Real.log x)
    rw [mul_comm d (Real.log x),←Real.rpow_def_of_pos hx0] at H
    have hbase : 1-x^d≤4*d := by nlinarith [mul_le_mul_of_nonneg_left hlog' hd]
    have hpow : x^d≤1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hx0.le hx1 hd
    have hs : x^(-(1/2:ℝ))≤4 := by
      calc
        _≤(1/4:ℝ)^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
        _≤(1/4:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _=4 := by norm_num
    rw [abs_of_nonpos (sub_nonpos.mpr hpow)]
    calc
      _=(1-x^d)*x^(-(2:ℝ)) := by ring
      _≤4*d*x^(-(2:ℝ)) := mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hx0.le _)
      _=4*d*x^(-(1/2:ℝ))*x^(-(3/2:ℝ)) := by rw [mul_assoc (4*d),←Real.rpow_add hx0]; norm_num
      _≤_ := mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hs hd]) (Real.rpow_nonneg hx0.le _)

/-- The vector version; after scaling the distance by r, no logarithmic
loss in the exponent perturbation remains on the retained scales. -/
theorem w1_variant_normal_kernel_difference {α : ℝ} (hα : 7/4≤α ∧ α≤2)
    (z : Pos) (hz : 1/4≤‖z‖) :
    ‖rieszKernel α z-rieszKernel 2 z‖≤16*(2-α)*‖z‖^(-(3/2:ℝ)) := by
  have hp : 0<‖z‖ := by linarith
  have hn : z≠0 := norm_pos_iff.mp hp
  have he : rieszKernel α z=‖z‖^(2-α) • rieszKernel 2 z := by
    rw [rieszKernel_of_ne_zero α hn,rieszKernel_of_ne_zero 2 hn,smul_smul,←Real.rpow_add hp]
    congr 1
    ring
  rw [he, show ‖z‖^(2-α) • rieszKernel 2 z-rieszKernel 2 z = (‖z‖^(2-α)-1) • rieszKernel 2 z by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,norm_rieszKernel 2 hn]
  exact w1_variant_power_difference hz (by linarith [hα.2]) (by linarith [hα.1])

end RieszChaos.ProofsB
