module
public import RieszChaos.ProofsB.InfoData.VariantBackgroundSeries

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Dyadic block amplitudes of the manuscript make the background
derivative costs summable through the stipulated rank M+10. -/
theorem w1_variant_geometric_background (M : ℕ) (C : ℕ→ℝ) (hC : ∀ r,0≤C r)
    (m : ℕ→ℕ) (a : ℕ→ℝ) (hm : ∀ j,2^(j+1)≤m j) (ha : ∀ j,0≤a j)
    (hsmall : ∀ j,a j≤(m j:ℝ)^(-(M+25:ℝ))) :
    ∀ r≤M+10,Summable (fun j=>a j*(C r*(m j:ℝ)^(3+r))) := by
  intro r hr
  have hgeom : Summable (fun j : ℕ=>C r*(1/2:ℝ)^j) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left _
  apply Summable.of_nonneg_of_le (fun j=>mul_nonneg (ha j) (mul_nonneg (hC r) (by positivity))) _ hgeom
  intro j
  have hm' : (2:ℝ)^(j+1)≤m j := by exact_mod_cast hm j
  have hm2 : (1:ℝ)≤m j := by
    exact (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hm'
  have hm0 : (0:ℝ)<m j := zero_lt_one.trans_le hm2
  have hexp : -(M+25:ℝ)+(3+r:ℕ)≤-1 := by
    have hrr : (r:ℝ)≤(M:ℝ)+10 := by exact_mod_cast hr
    push_cast
    linarith
  calc
    _ ≤ (m j:ℝ)^(-(M+25:ℝ))*(C r*(m j:ℝ)^(3+r)) :=
      mul_le_mul_of_nonneg_right (hsmall j) (mul_nonneg (hC r) (by positivity))
    _ = C r*(m j:ℝ)^(-(M+25:ℝ)+(3+r:ℕ)) := by
      rw [← Real.rpow_natCast, Real.rpow_add hm0]
      ring
    _ ≤ C r*(m j:ℝ)^(-1:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm2 hexp) (hC r)
    _ ≤ C r*((2:ℝ)^j)⁻¹ := by
      rw [Real.rpow_neg_one]
      apply mul_le_mul_of_nonneg_left _ (hC r)
      apply inv_anti₀ (by positivity)
      apply le_trans _ hm'
      rw [pow_succ]
      linarith [show 0≤(2:ℝ)^j by positivity]
    _ = _ := by rw [← inv_pow]; norm_num

end RieszChaos.ProofsB
