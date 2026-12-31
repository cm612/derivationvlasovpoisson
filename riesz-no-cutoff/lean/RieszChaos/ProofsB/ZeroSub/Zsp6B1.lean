module

public import RieszChaos.ProofsB.N2Force.N2ForceVisit
public import RieszChaos.Proofs.BeKernel

/-! # zsp_6, part B1: kernel bounds used for the integrability of the pair terms -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The Riesz kernel is bounded by one outside the unit ball. -/
theorem zsp6_rieszKernel_le_one {α : ℝ} (hα : 0 < α) {v : Pos} (hv : 1 ≤ ‖v‖) :
    ‖rieszKernel α v‖ ≤ 1 := by
  have h0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv; norm_num at hv
  rw [norm_rieszKernel α h0]
  exact Real.rpow_le_one_of_one_le_of_nonpos hv (by linarith)

/-- Truncation of the Riesz kernel: `|1 - χ| ≤ 1`, so the regularised kernel is dominated. -/
theorem zsp6_regKernel_norm_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (v : Pos) : ‖regularisedKernel α χ R v‖ ≤ ‖rieszKernel α v‖ := by
  unfold regularisedKernel
  rw [if_pos hR, norm_smul, Real.norm_eq_abs]
  have hc := hχ.mem_Icc (div_nonneg (norm_nonneg v) hR.le)
  have h1 : |1 - χ (‖v‖ / R)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
  calc |1 - χ (‖v‖ / R)| * ‖rieszKernel α v‖ ≤ 1 * ‖rieszKernel α v‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖rieszKernel α v‖ := one_mul _

/-- The convolution of the Riesz kernel with the weight `(1 + |y|)^{-4}` is finite. -/
theorem zsp6_convol_lt_top {α : ℝ} (hα0 : 0 < α) (hα3 : α < 3) (x : Pos) :
    ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos)
      < ⊤ := by
  obtain ⟨C, _, hball⟩ := RieszChaos.N2.integral_ball_rieszKernel_norm_le (α := α) hα0 hα3
  set G : Pos → ℝ := (Metric.ball x 1).indicator (fun y : Pos => ‖rieszKernel α (x - y)‖) with hG
  have hmeas : MeasurableSet (Metric.ball x (1:ℝ)) := measurableSet_ball
  have hint : Integrable G (volume : Measure Pos) :=
    (integrable_indicator_iff hmeas).2 (hball x).1
  have hsplit : ∀ y : Pos, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y) ≤
      ENNReal.ofReal (G y) + ENNReal.ofReal (bkA y) := by
    intro y
    by_cases hy : y ∈ Metric.ball x 1
    · rw [hG, Set.indicator_of_mem hy]
      have hb : ENNReal.ofReal (bkA y) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (bkA_le_one y)
      calc ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y)
          ≤ ENNReal.ofReal ‖rieszKernel α (x - y)‖ * 1 := mul_le_mul_of_nonneg_left hb zero_le
        _ = _ := mul_one _
        _ ≤ _ := le_add_right le_rfl
    · rw [hG, Set.indicator_of_notMem hy, ENNReal.ofReal_zero, zero_add]
      have hn : 1 ≤ ‖x - y‖ := by
        rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
        exact hy
      have hk : ENNReal.ofReal ‖rieszKernel α (x - y)‖ ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (zsp6_rieszKernel_le_one hα0 hn)
      calc ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y)
          ≤ 1 * ENNReal.ofReal (bkA y) := mul_le_mul_of_nonneg_right hk zero_le
        _ = ENNReal.ofReal (bkA y) := one_mul _
  have hfin1 : ∫⁻ y, ENNReal.ofReal (G y) ∂(volume : Measure Pos) < ⊤ :=
    hint.lintegral_lt_top
  calc ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos)
      ≤ ∫⁻ y, (ENNReal.ofReal (G y) + ENNReal.ofReal (bkA y)) ∂(volume : Measure Pos) :=
          lintegral_mono hsplit
    _ = ∫⁻ y, ENNReal.ofReal (G y) ∂(volume : Measure Pos)
        + ∫⁻ y, ENNReal.ofReal (bkA y) ∂(volume : Measure Pos) :=
          lintegral_add_left' (hint.aemeasurable.ennreal_ofReal) _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hfin1, bkA_integral_lt_top⟩

end RieszChaos.ProofsB
