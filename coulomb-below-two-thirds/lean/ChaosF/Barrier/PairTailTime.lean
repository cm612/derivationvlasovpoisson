module

public import ChaosF.MathlibImports

/-! # Section 13, B5 (pair tail): the time scale `c₀ (c₂/(NP))^{3/2} √N` in closed form. Helpers prefixed `pt_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open Filter Topology

theorem pt_rpow32 {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num)]
  simp

/-- `(c₂/(NP))^{3/2} √N = (c₂/(NP)) √(c₂/P)`. -/
theorem pt_time_eq (c₂ N P : ℝ) (hc : 0 ≤ c₂) (hN : 0 < N) (hP : 0 < P) :
    (c₂ / (N * P)) ^ (3 / 2 : ℝ) * Real.sqrt N = (c₂ / (N * P)) * Real.sqrt (c₂ / P) := by
  have hx : 0 ≤ c₂ / (N * P) := by positivity
  rw [pt_rpow32 hx, mul_assoc, ← Real.sqrt_mul hx]
  congr 2
  field_simp

/-- `u_N = N^{-1/3} → 0`. -/
theorem pt_tendsto_u : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _)] using h

/-- `v_N = (log N)² N^{-1/3} → 0`. -/
theorem pt_tendsto_v : Tendsto (fun N : ℕ => Real.log N ^ 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
  have hlo := (isLittleO_log_rpow_rpow_atTop (s := 1 / 3) 2 (by norm_num)).tendsto_div_nhds_zero
  have h := hlo.comp tendsto_natCast_atTop_atTop
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_def, Real.rpow_natCast, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [div_eq_mul_inv]
  norm_cast

end ChaosF.BarrierProofs
