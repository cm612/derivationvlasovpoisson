module

public import VPFPChaos.Tracking.F1.InitFacts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Block F1: single-pair small-ball bound for the spatial marginal

This file proves the uniform small-ball bound for a pair of independent positions
drawn from the spatial marginal of the initial measure.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A bounded spatial density gives a uniform small-ball bound for a pair of independent
positions. -/
theorem trkF1_pair_smallBall_le {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((marginalX (initialMeasure fIn)).prod (marginalX (initialMeasure fIn)))
        {p : Pos × Pos | ‖p.1 - p.2‖ ≤ ε}
      ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3) := by
  classical
  have hρm : Measurable (trkF1_rho fIn) := trkF1_rho_measurable hfm
  have hprof : ∀ x : Pos, (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ≤ 1 := by
    intro x
    have h := Real.rpow_le_rpow_of_nonpos (x := (1 : ℝ)) (y := 1 + ‖x‖ ^ 2)
      (z := -(m / 2)) one_pos (by nlinarith [sq_nonneg ‖x‖]) (by linarith)
    simpa using h
  have hB : ∀ x : Pos, trkF1_rho fIn x ≤ ENNReal.ofReal Cρ := by
    intro x
    refine (hρ x).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ≤ Cρ * 1 :=
      mul_le_mul_of_nonneg_left (hprof x) hCρ
    simpa using h1
  have hSmeas : MeasurableSet {p : Pos × Pos | ‖p.1 - p.2‖ ≤ ε} := by
    have hcont : Continuous fun p : Pos × Pos => ‖p.1 - p.2‖ := by fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  rw [Measure.prod_apply hSmeas]
  have hsec : ∀ x : Pos,
      Prod.mk x ⁻¹' {p : Pos × Pos | ‖p.1 - p.2‖ ≤ ε} = Metric.closedBall x ε := by
    intro x
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  simp_rw [hsec]
  have hball : ∀ x : Pos,
      (marginalX (initialMeasure fIn)) (Metric.closedBall x ε)
        ≤ ENNReal.ofReal Cρ * volume (Metric.closedBall x ε) := by
    intro x
    rw [trkF1_marginalX_eq fIn hfm, withDensity_apply _ measurableSet_closedBall]
    calc (∫⁻ y in Metric.closedBall x ε, trkF1_rho fIn y ∂volume)
        ≤ ∫⁻ y in Metric.closedBall x ε, ENNReal.ofReal Cρ ∂volume :=
          setLIntegral_mono measurable_const (fun y _ => hB y)
      _ = ENNReal.ofReal Cρ * volume (Metric.closedBall x ε) :=
          setLIntegral_const _ _
  calc (∫⁻ x : Pos, (marginalX (initialMeasure fIn)) (Metric.closedBall x ε)
        ∂(marginalX (initialMeasure fIn)))
      ≤ ∫⁻ x : Pos, ENNReal.ofReal Cρ * volume (Metric.closedBall x ε)
          ∂(marginalX (initialMeasure fIn)) := lintegral_mono hball
    _ = ENNReal.ofReal Cρ *
          ∫⁻ x : Pos, volume (Metric.closedBall x ε)
            ∂(marginalX (initialMeasure fIn)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal Cρ * volume (Metric.closedBall (0 : Pos) ε) := by
        congr 1
        have hconst : ∀ x : Pos, volume (Metric.closedBall x ε) =
            volume (Metric.closedBall (0 : Pos) ε) := fun x =>
          Measure.addHaar_closedBall_center volume x ε
        simp_rw [hconst]
        rw [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal Cρ * (ENNReal.ofReal (ε ^ 3) * volume (Metric.ball (0 : Pos) 1)) := by
        congr 1
        rw [Measure.addHaar_closedBall volume (0 : Pos) hε, finrank_euclideanSpace_fin]
    _ = ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3) := by
        have hVeq : volume (Metric.ball (0 : Pos) 1) =
            ENNReal.ofReal (volume.real (Metric.ball (0 : Pos) 1)) := by
          rw [measureReal_def, ENNReal.ofReal_toReal]
          exact measure_ball_lt_top.ne
        have hVnonneg : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
        rw [hVeq]
        calc ENNReal.ofReal Cρ *
              (ENNReal.ofReal (ε ^ 3) * ENNReal.ofReal (volume.real (Metric.ball (0 : Pos) 1)))
            = (ENNReal.ofReal Cρ * ENNReal.ofReal (ε ^ 3)) *
                ENNReal.ofReal (volume.real (Metric.ball (0 : Pos) 1)) := by rw [mul_assoc]
          _ = ENNReal.ofReal (Cρ * ε ^ 3) *
                ENNReal.ofReal (volume.real (Metric.ball (0 : Pos) 1)) := by
              rw [← ENNReal.ofReal_mul hCρ]
          _ = ENNReal.ofReal ((Cρ * ε ^ 3) * volume.real (Metric.ball (0 : Pos) 1)) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hCρ (pow_nonneg hε 3))]
          _ = ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3) := by
              congr 1
              ring

end VPFPChaos.Tracking.F1
