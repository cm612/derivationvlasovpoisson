module

public import RieszChaos.ProofsB.Cut.RepRowClose
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped Topology

private theorem cut_repeat_eventually_power_le (C x y : ℝ) (hxy : x < y) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ x ≤ (N : ℝ) ^ y := by
  have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (x - y)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hxy)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  filter_upwards [hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop (1 : ℕ)] with N hle hN
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmul := mul_le_mul_of_nonneg_right (show C * (N : ℝ) ^ (x - y) ≤ 1 from hle)
    (Real.rpow_nonneg hN₀.le y)
  rwa [one_mul, mul_assoc, ← Real.rpow_add hN₀, sub_add_cancel] at hmul

/-- The S5 comparison errors satisfy the scale requirements of the
directional estimate and the ballistic comparison. -/
theorem cut_repeat_row_scales (row : ScalesRow) (hrow : IsSignScaleRow row) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      L * signH row N ≤ 1 / 12 ∧
      4 * signB row N * predictionTarget row N 0 ≤ signRstar row N ∧
      4 * (signB row N / signH row N) * predictionTarget row N 0 ≤ signW row N / 8 ∧
      3 * signRstar row N ≤ 3 * signW row N / 4 := by
  have hx : -(row.b : ℝ) + (-predictionA0 row + predictionKappa) < -(row.Rstar : ℝ) := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA0, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  have hy : -(row.b : ℝ) - -(row.h : ℝ) + (-predictionA0 row + predictionKappa) <
      -(row.w : ℝ) := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA0, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  have hz : -(row.Rstar : ℝ) < -(row.w : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hh : -(row.h : ℝ) < 0 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  filter_upwards [cut_repeat_eventually_power_le (12 * L) _ _ hh,
    cut_repeat_eventually_power_le 4 _ _ hx, cut_repeat_eventually_power_le 32 _ _ hy,
    cut_repeat_eventually_power_le 4 _ _ hz, eventually_ge_atTop (1 : ℕ)]
    with N hL hpos hvel hR hN
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  simp only [Real.rpow_zero] at hL
  change (12 * L) * signH row N ≤ 1 at hL
  change 4 * signRstar row N ≤ signW row N at hR
  rw [Real.rpow_add hN₀] at hpos hvel
  rw [Real.rpow_sub hN₀] at hvel
  simp only [signB, signH, signRstar, signW, lengthScale, predictionTarget, if_true]
  simp only [signH, signRstar, signW, lengthScale] at hL hR
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hL, hpos, hvel, hR]

end RieszChaos.ProofsB
