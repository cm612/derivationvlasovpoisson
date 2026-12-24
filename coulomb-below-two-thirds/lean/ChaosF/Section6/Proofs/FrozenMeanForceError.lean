module
public import ChaosF.Section6.Proofs.FrozenMeanTruncJets
public import ChaosF.Section6.Proofs.FrozenMeanAffineError

@[expose] public section
namespace ChaosF.S6
open Set Metric

/-- The segment between the true and affine force arguments is contained
in a common coarse ball.  The relative powers are kept here so its
first- and second-derivative estimates can be used with the same row. -/
theorem frozen_trunc_derivative_ball {B : ℕ → ℝ} {r : ℝ} {K : Pos → Pos}
    (hK : IsTrunc B r K) (hr : 0<r) (A : ℝ) (hA : 0≤A)
    (z y : Pos) (hy : y∈ball z (A*r)) :
    ‖fderiv ℝ K y‖ ≤ (max 0 (B 1)*(1+A)^3)*((r+‖z‖)^3)⁻¹ ∧
    ‖iteratedFDeriv ℝ 2 K y‖ ≤ (max 0 (B 2)*(1+A)^4)*((r+‖z‖)^3)⁻¹/r := by
  let u := r+‖y‖
  let v := r+‖z‖
  have hu : 0<u := by dsimp [u]; positivity
  have hv : 0<v := by dsimp [v]; positivity
  have hru : r≤u := le_add_of_nonneg_right (norm_nonneg _)
  have huv : v≤(1+A)*u := by
    have h := norm_sub_le y (y-z)
    rw [sub_sub_cancel] at h
    have hy' := mem_ball.mp hy
    rw [dist_eq_norm] at hy'
    dsimp [u,v] at *
    nlinarith [mul_nonneg hA (norm_nonneg y)]
  have hp (k : ℕ) : (u^k)⁻¹≤(1+A)^k*(v^k)⁻¹ := by
    rw [←one_div,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,←mul_pow]
    exact pow_le_pow_left₀ hv.le huv _
  have h1 := hK.bounds 1 y
  have h2 := hK.bounds 2 y
  norm_num at h1 h2
  change ‖fderiv ℝ K y‖ ≤ B 1*(u^3)⁻¹ at h1
  change ‖iteratedFDeriv ℝ 2 K y‖ ≤ B 2*(u^4)⁻¹ at h2
  have hm (j : ℕ) : 0 ≤ max 0 (B j) := le_max_left _ _
  constructor
  · exact h1.trans (((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (hp 3) (hm 1))).trans_eq (by ring))
  · have h4 : (u^4)⁻¹ ≤ ((1+A)^3*(v^3)⁻¹)/r := by
      have hi : u⁻¹≤r⁻¹ := inv_anti₀ hr hru
      rw [show (u^4)⁻¹=(u^3)⁻¹*u⁻¹ by field_simp,div_eq_mul_inv]
      exact mul_le_mul (hp 3) hi (by positivity) (by positivity)
    calc
      _ ≤ max 0 (B 2)*(u^4)⁻¹ :=
        h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ ≤ max 0 (B 2)*((1+A)^3*(v^3)⁻¹/r) :=
        mul_le_mul_of_nonneg_left h4 (hm 2)
      _ ≤ max 0 (B 2)*((1+A)^4*(v^3)⁻¹/r) := by
        apply mul_le_mul_of_nonneg_left _ (hm 2)
        apply div_le_div_of_nonneg_right _ hr.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [show (1+A)^4=(1+A)^3*(1+A) by ring]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring

end ChaosF.S6
