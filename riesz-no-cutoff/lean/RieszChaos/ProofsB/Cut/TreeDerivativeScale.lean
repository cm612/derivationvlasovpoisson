module

public import RieszChaos.ProofsB.S5.Local.S5LocalRateArith

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Real
open scoped Topology

/-- One fine background derivative may cost the fine row target. The
coarse row in the tested position step absorbs that factor on both rows. -/
theorem cut_tree_coarse_fine_target_tendsto_zero (row : ScalesRow)
    (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ => predictionTarget row N 0 * predictionTarget row N 1) atTop (𝓝 0) := by
  have hexp : -predictionA0 row + predictionKappa + (predictionA1 row + predictionKappa) < 0 := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA0, predictionA1, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^
      (-predictionA0 row + predictionKappa + (predictionA1 row + predictionKappa))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  simp only [predictionTarget, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Real.rpow_add hN']

/-- An eventual contraction for a tested position step with a coarse
background contribution and a single fine background derivative. -/
theorem cut_tree_eventually_derivative_margin (row : ScalesRow)
    (hrow : IsSignScaleRow row) (A B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      predictionTarget row N 0 * (A + B * predictionTarget row N 1) < δ := by
  have hzero := (tendsto_predictionTarget_zero_zero row hrow).mul_const A
  have hprod := (cut_tree_coarse_fine_target_tendsto_zero row hrow).const_mul B
  have hlim := hzero.add hprod
  rw [zero_mul, mul_zero, zero_add] at hlim
  have h := hlim.eventually (Iio_mem_nhds hδ)
  filter_upwards [h] with N hN
  change _ < δ at hN
  convert hN using 1
  ring

end RieszChaos.ProofsB
