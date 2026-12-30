module

public import RieszChaos.ProofsB.InfoGram.FiniteBackgroundSeries

/-! # A fixed finite-order width still supports all required derivatives -/

@[expose] public section
namespace RieszChaos.ProofsB

theorem finite_dyadic_amplitude_envelope (M : ℕ) (m : ℕ→ℕ)
    (hm : ∀ j,2^(j+1)≤m j) (d : ℕ) (hd : d≤M+10) (j : ℕ) :
    2*((m j:ℝ)^(-(M+25:ℝ)))*denseGridBumpBound d*(m j:ℝ)^(3+d) ≤
      denseGridBumpBound d*((1:ℝ)/2)^j := by
  have hC : 0≤2*denseGridBumpBound d := mul_nonneg (by norm_num) (dense_grid_bump_bound_nonneg _)
  have hj : (1:ℝ)≤m j := by
    exact_mod_cast (show (1:ℕ)≤m j from (Nat.one_le_pow _ _ (by norm_num : 0<(2:ℕ))).trans (hm j))
  have hj' : 0<(m j:ℝ) := zero_lt_one.trans_le hj
  have hd' : (3:ℝ)+d-(M+25:ℝ)≤ -1 := by
    have hdR : (d:ℝ)≤(M:ℝ)+10 := by exact_mod_cast hd
    linarith
  have hcut : (m j:ℝ)^(-(M+25:ℝ))*(m j:ℝ)^(3+d) ≤ (m j:ℝ)⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_add hj']
    rw [←Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hj
    push_cast
    linarith
  calc
    _ = (2*denseGridBumpBound d)*((m j:ℝ)^(-(M+25:ℝ))*(m j:ℝ)^(3+d)) := by ring
    _ ≤ (2*denseGridBumpBound d)*(m j:ℝ)⁻¹ := mul_le_mul_of_nonneg_left hcut hC
    _ ≤ (2*denseGridBumpBound d)*((2:ℝ)^(j+1))⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by exact_mod_cast hm j)) hC
    _ = denseGridBumpBound d*((1:ℝ)/2)^j := by
      rw [pow_succ,mul_inv,mul_comm (a:=((2:ℝ)^j)⁻¹),←inv_pow,one_div]
      ring

theorem finite_dyadic_envelope_sum (M : ℕ) (m : ℕ→ℕ)
    (hm : ∀ j,2^(j+1)≤m j) (d : ℕ) (hd : d≤M+10) :
    (∑' j,2*((m j:ℝ)^(-(M+25:ℝ)))*denseGridBumpBound d*(m j:ℝ)^(3+d)) ≤
      2*denseGridBumpBound d := by
  have hG := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1:ℝ)/2‖<1)).mul_left
    (denseGridBumpBound d)
  have hStep := finite_dyadic_amplitude_envelope M m hm d hd
  have hSum := hG.of_nonneg_of_le (fun j=>by positivity [dense_grid_bump_bound_nonneg d]) hStep
  refine (hSum.tsum_le_tsum hStep hG).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2<1)]
  ring

end RieszChaos.ProofsB
