module

public import RieszChaos.ProofsB.SoftReverse.SdkWk2

/-! # Row and column bounds of `sdyW`: lattice of lemmas (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- The singular part `‖u‖⁻²` restricted to the unit ball. -/
noncomputable def sdkG (u : Pos) : ℝ :=
  Set.indicator (Metric.ball (0 : Pos) 1) (fun _v : Pos => ‖_v‖ ^ (-(2 : ℝ))) u

lemma sdk_G_integrable : Integrable sdkG (volume : Measure Pos) := by
  have hfr : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]; simp
  have hloc : IntegrableOn (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (Metric.ball (0 : Pos) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos))
      (f := fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (C := 1) (α := 2) (r := 1) ?_ ?_ ?_ ?_
    · rw [hfr]; norm_num
    · rw [hfr]; norm_num
    · refine Filter.Eventually.of_forall fun u => ?_
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  exact (integrable_indicator_iff measurableSet_ball).2 hloc

/-- `∫⁻ sdkG⁺ < ∞`: the singular constant. -/
lemma sdk_K0_lt_top : ∫⁻ u : Pos, ENNReal.ofReal (sdkG u) < ∞ :=
  sdk_G_integrable.lintegral_lt_top

/-- The constant `K₀ = ∫⁻ (sdkG)⁺`. -/
noncomputable def sdkK0 : ℝ≥0∞ := ∫⁻ u : Pos, ENNReal.ofReal (sdkG u)

/-- Nonnegativity of `sdkG`. -/
lemma sdk_G_nonneg (u : Pos) : 0 ≤ sdkG u :=
  Set.indicator_nonneg (fun v _ => Real.rpow_nonneg (norm_nonneg _) _) u

/-- Pointwise: `E₂(u) ≤ 1 + G(u)` for `u ≠ 0`. -/
lemma sdk_E2_le_one_add_G {d : ℝ} (_hd : 0 < d) {u : Pos} (hu : u ≠ 0) :
    sdyE 2 d u ≤ 1 + sdkG u := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hp : 0 < max ‖u‖ d := lt_of_lt_of_le hn (le_max_left _ _)
  unfold sdyE
  by_cases h1 : ‖u‖ < 1
  · have hmem : u ∈ Metric.ball (0 : Pos) 1 := mem_ball_zero_iff.2 h1
    unfold sdkG
    rw [Set.indicator_of_mem hmem]
    have := Real.rpow_le_rpow_of_nonpos hn (le_max_left ‖u‖ d) (show (-(2 : ℝ)) ≤ 0 by norm_num)
    have h2 : 0 ≤ max ‖u‖ d ^ (-(2 : ℝ)) := Real.rpow_nonneg hp.le _
    linarith
  · have hp1 : 1 ≤ max ‖u‖ d := le_trans (not_lt.1 h1) (le_max_left _ _)
    have := Real.rpow_le_one_of_one_le_of_nonpos hp1 (show (-(2 : ℝ)) ≤ 0 by norm_num)
    linarith [sdk_G_nonneg u]

end RieszChaos.ProofsB
