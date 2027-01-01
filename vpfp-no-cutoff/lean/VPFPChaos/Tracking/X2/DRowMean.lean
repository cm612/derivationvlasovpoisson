module

public import VPFPChaos.Tracking.X2.DRowBasic
public import VPFPChaos.Tracking.X2.OmegaEstimates
public import VPFPChaos.Tracking.X2.TailMoment
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# X2: deterministic and probabilistic estimates for the maximal row

This file prepares the maximal-row summand of `trkX2_D`: the pointwise real kernel
`trkX2_rowPhi`, its uniform mean bound under the spatial marginal of `initialMeasure fIn`,
and the identity of the `ℝ≥0∞` row with the `ofReal` of its real counterpart.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- **Uniform mean bound for the row kernel.** For every centre `x`,
`∫ |x-y|⁻² 1_{R < |x-y|} dν(y) ≤ C₀ (∫e^{-κ|v|²})(∫⟨y⟩^{-m} + 4π)`. -/
theorem trkX2_rowPhi_mean_le {fIn : Phase → ℝ} {C0 m κ : ℝ}
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    (R : ℝ) (x : Pos) :
    ∫⁻ y : Pos, ENNReal.ofReal (trkX2_rowPhi R x y) ∂(marginalX (initialMeasure fIn))
      ≤ ENNReal.ofReal (trkX2_rowMeanConst C0 m κ) := by
  classical
  have hrowx : Measurable fun y : Pos => trkX2_rowPhi R x y := by
    unfold trkX2_rowPhi
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_const
        (by fun_prop : Measurable fun y : Pos => ‖x - y‖)
    · fun_prop
  have hg : Measurable fun y : Pos => ENNReal.ofReal (trkX2_rowPhi R x y) :=
    ENNReal.measurable_ofReal.comp hrowx
  have hmarg := trkX2_marginalX_le_density hfm hnn hC0 hm hκ hbound
    (fun y : Pos => ENNReal.ofReal (trkX2_rowPhi R x y)) hg
  refine hmarg.trans ?_
  have hCv : 0 ≤ C0 * trkX2_velInt κ := mul_nonneg hC0.le (trkX2_velInt_nonneg κ)
  have hpoly_nn : ∀ y : Pos, 0 ≤ (1 + ‖y‖ ^ 2) ^ (-(m / 2)) := fun y =>
    Real.rpow_nonneg (by positivity) _
  have hpoly_le1 : ∀ y : Pos, (1 + ‖y‖ ^ 2) ^ (-(m / 2)) ≤ 1 :=
    fun y => trkX2_poly_le_one m (by linarith) y
  have hdens_eq : ∀ y : Pos,
      ENNReal.ofReal (C0 * trkX2_velInt κ * (1 + ‖y‖ ^ 2) ^ (-(m / 2)))
        = ENNReal.ofReal (C0 * trkX2_velInt κ) *
            ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) := by
    intro y
    rw [ENNReal.ofReal_mul hCv]
  have hterm : ∀ y : Pos,
      ENNReal.ofReal (trkX2_rowPhi R x y) * trkX2_rowDensity C0 m κ y
        ≤ ENNReal.ofReal (C0 * trkX2_velInt κ) *
            ((Metric.closedBall x 1).indicator
              (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y
              + ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2)))) := by
    intro y
    unfold trkX2_rowDensity
    rw [hdens_eq y]
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (trkX2_rowPhi R x y)), mul_assoc]
    rw [← ENNReal.ofReal_mul (trkX2_rowPhi_nonneg R x y)]
    refine mul_le_mul_right ?_ _
    by_cases hy : y ∈ Metric.closedBall x 1
    · have hd : ‖x - y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      rw [Set.indicator_of_mem hy]
      have hrow_le : trkX2_rowPhi R x y ≤ (‖x - y‖ ^ 2)⁻¹ := by
        unfold trkX2_rowPhi
        split_ifs with h
        · exact le_rfl
        · positivity
      have hprod : trkX2_rowPhi R x y * (1 + ‖y‖ ^ 2) ^ (-(m / 2))
          ≤ (‖x - y‖ ^ 2)⁻¹ := by
        calc trkX2_rowPhi R x y * (1 + ‖y‖ ^ 2) ^ (-(m / 2))
            ≤ trkX2_rowPhi R x y * 1 :=
              mul_le_mul_of_nonneg_left (hpoly_le1 y) (trkX2_rowPhi_nonneg R x y)
          _ = trkX2_rowPhi R x y := mul_one _
          _ ≤ (‖x - y‖ ^ 2)⁻¹ := hrow_le
      calc ENNReal.ofReal (trkX2_rowPhi R x y * (1 + ‖y‖ ^ 2) ^ (-(m / 2)))
          ≤ ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) := ENNReal.ofReal_le_ofReal hprod
        _ ≤ ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) + ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) :=
            le_add_right le_rfl
    · have hd : ¬ ‖x - y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      rw [Set.indicator_of_notMem hy]
      have hd1 : 1 < ‖x - y‖ := lt_of_not_ge hd
      have hrow_le : trkX2_rowPhi R x y ≤ 1 := by
        unfold trkX2_rowPhi
        split_ifs with h
        · have hpos : 0 < ‖x - y‖ := lt_trans zero_lt_one hd1
          have hsq : 1 < ‖x - y‖ ^ 2 := by nlinarith
          exact inv_le_one_of_one_le₀ hsq.le
        · exact zero_le_one
      calc ENNReal.ofReal (trkX2_rowPhi R x y * (1 + ‖y‖ ^ 2) ^ (-(m / 2)))
          ≤ ENNReal.ofReal (1 * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_right hrow_le (hpoly_nn y)
        _ = ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) := by rw [one_mul]
        _ ≤ 0 + ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) := by rw [zero_add]
  have hind_meas : Measurable fun y : Pos =>
      (Metric.closedBall x 1).indicator (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y := by
    refine Measurable.indicator ?_ Metric.isClosed_closedBall.measurableSet
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hind_meas' : Measurable fun y : Pos =>
      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) := by fun_prop
  have hint1 : ∫⁻ y : Pos, ENNReal.ofReal (trkX2_rowPhi R x y) * trkX2_rowDensity C0 m κ y
        ∂(volume : Measure Pos)
      ≤ ENNReal.ofReal (C0 * trkX2_velInt κ) *
          ∫⁻ y : Pos, ((Metric.closedBall x 1).indicator
              (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y
              + ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2)))) ∂(volume : Measure Pos) := by
    calc ∫⁻ y : Pos, ENNReal.ofReal (trkX2_rowPhi R x y) * trkX2_rowDensity C0 m κ y
          ∂(volume : Measure Pos)
        ≤ ∫⁻ y : Pos, ENNReal.ofReal (C0 * trkX2_velInt κ) *
            ((Metric.closedBall x 1).indicator
              (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y
              + ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2)))) ∂(volume : Measure Pos) :=
          lintegral_mono hterm
      _ = ENNReal.ofReal (C0 * trkX2_velInt κ) *
            ∫⁻ y : Pos, ((Metric.closedBall x 1).indicator
              (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y
              + ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2)))) ∂(volume : Measure Pos) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine hint1.trans ?_
  have hsum : ∫⁻ y : Pos, ((Metric.closedBall x 1).indicator
        (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y
        + ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2)))) ∂(volume : Measure Pos)
      = (∫⁻ y : Pos, (Metric.closedBall x 1).indicator
          (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y ∂(volume : Measure Pos))
        + (∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂(volume : Measure Pos)) :=
    lintegral_add_left hind_meas _
  rw [hsum]
  have hsum_bound : (∫⁻ y : Pos, (Metric.closedBall x 1).indicator
          (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y ∂(volume : Measure Pos))
        + (∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂(volume : Measure Pos))
      ≤ ENNReal.ofReal (4 * Real.pi) + ENNReal.ofReal (trkX2_posInt m) := by
    refine add_le_add (trkX2_lintegral_inv_sq_ball_le x) ?_
    rw [trkX2_posInt_eq_lintegral m hm]
  refine (mul_le_mul_right hsum_bound _).trans ?_
  have hfin : ENNReal.ofReal (C0 * trkX2_velInt κ) *
      (ENNReal.ofReal (4 * Real.pi) + ENNReal.ofReal (trkX2_posInt m))
      = ENNReal.ofReal (trkX2_rowMeanConst C0 m κ) := by
    rw [← ENNReal.ofReal_add (by positivity) (trkX2_posInt_nonneg m),
      ← ENNReal.ofReal_mul hCv]
    unfold trkX2_rowMeanConst
    congr 1
    ring
  rw [hfin]


end VPFPChaos.Tracking.X2
