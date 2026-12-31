module

public import RieszChaos.ProofsB.SignCore.Sgt4B1
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The lintegral of the kernel over a ball, through polar coordinates. -/
theorem sgt4b_ball_core (d : ℝ) {l R : ℝ} (hl : 0 < l) (hR : 0 ≤ R) :
    ∫⁻ y in closedBall (0 : Pos) R, ENNReal.ofReal (1 + (l + ‖y‖) ^ (-3 + d)) ≤
      ENNReal.ofReal ((3 * volume.real (ball (0 : Pos) 1)) *
        (R ^ 3 / 3 + ∫ y in (0 : ℝ)..R, (l + y) ^ (d - 1))) := by
  have hint : IntegrableOn (fun y : Pos => 1 + (l + ‖y‖) ^ (-3 + d))
      (closedBall (0 : Pos) R) :=
    (sgt4b_cont l d hl).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hnn : 0 ≤ᵐ[volume.restrict (closedBall (0 : Pos) R)]
      (fun y : Pos => 1 + (l + ‖y‖) ^ (-3 + d)) :=
    ae_of_all _ (fun y => by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  apply ENNReal.ofReal_le_ofReal
  have hF : (closedBall (0 : Pos) R).indicator (fun y : Pos => 1 + (l + ‖y‖) ^ (-3 + d)) =
      fun y : Pos => (Iic R).indicator (fun r : ℝ => 1 + (l + r) ^ (-3 + d)) ‖y‖ := by
    funext y
    by_cases hy : y ∈ closedBall (0 : Pos) R
    · have hy' : ‖y‖ ∈ Iic R := by simpa using hy
      rw [indicator_of_mem hy, indicator_of_mem hy']
    · have hy' : ‖y‖ ∉ Iic R := by simpa using hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  have hpol := integral_fun_norm_addHaar (E := Pos) volume
    (fun r : ℝ => (Iic R).indicator (fun r : ℝ => 1 + (l + r) ^ (-3 + d)) r)
  have hdim : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  rw [hdim] at hpol
  rw [← integral_indicator measurableSet_closedBall, hF, hpol]
  -- the radial integral
  have hcont : ContinuousOn (fun y : ℝ => y ^ 2 + (l + y) ^ (d - 1)) (Icc 0 R) := by
    apply ContinuousOn.add (by fun_prop)
    apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx
    left
    linarith [hx.1]
  have hIcc : IntegrableOn (fun y : ℝ => y ^ 2 + (l + y) ^ (d - 1)) (Icc 0 R) :=
    hcont.integrableOn_Icc
  have hgi : Integrable (Set.indicator (Ioc 0 R) (fun y : ℝ => y ^ 2 + (l + y) ^ (d - 1)))
      (volume.restrict (Ioi 0)) :=
    (hIcc.mono_set Ioc_subset_Icc_self |>.mono_measure Measure.restrict_le_self).integrable_indicator
      measurableSet_Ioc
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • (Iic R).indicator
      (fun r : ℝ => 1 + (l + r) ^ (-3 + d)) y ≤
      R ^ 3 / 3 + ∫ y in (0 : ℝ)..R, (l + y) ^ (d - 1) := by
    have hle : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • (Iic R).indicator
        (fun r : ℝ => 1 + (l + r) ^ (-3 + d)) y ≤
        ∫ y in Ioi (0 : ℝ), Set.indicator (Ioc 0 R)
          (fun y : ℝ => y ^ 2 + (l + y) ^ (d - 1)) y := by
      apply integral_mono_of_nonneg
      · exact (ae_restrict_mem measurableSet_Ioi).mono (fun y hy => by
          simp only [smul_eq_mul]
          have : (0 : ℝ) ≤ (Iic R).indicator (fun r : ℝ => 1 + (l + r) ^ (-3 + d)) y := by
            by_cases h : y ∈ Iic R
            · rw [indicator_of_mem h]
              have : (0 : ℝ) ≤ (l + y) ^ (-3 + d) := Real.rpow_nonneg (by
                have : (0 : ℝ) < y := hy
                linarith) _
              linarith
            · rw [indicator_of_notMem h]
          have hy2 : (0 : ℝ) ≤ y ^ (3 - 1) := pow_nonneg (le_of_lt hy) _
          exact mul_nonneg hy2 this)
      · exact hgi
      · exact (ae_restrict_mem measurableSet_Ioi).mono (fun y hy => by
          have := sgt4b_radial_le l R d hl y hy
          simpa [smul_eq_mul] using this)
    refine hle.trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_add]
    · have hp : ∫ y in (0 : ℝ)..R, y ^ 2 = R ^ 3 / 3 := by
        rw [integral_pow]
        norm_num
      rw [hp]
    · exact (continuous_pow 2).intervalIntegrable _ _
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx
      left
      rw [uIcc_of_le hR] at hx
      linarith [hx.1]
  have hμ : 0 ≤ volume.real (ball (0 : Pos) 1) := measureReal_nonneg
  rw [nsmul_eq_mul, smul_eq_mul]
  calc ((3 : ℕ) : ℝ) * (volume.real (ball (0 : Pos) 1) *
        ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • (Iic R).indicator
          (fun r : ℝ => 1 + (l + r) ^ (-3 + d)) y)
      = 3 * (volume.real (ball (0 : Pos) 1) *
        ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • (Iic R).indicator
          (fun r : ℝ => 1 + (l + r) ^ (-3 + d)) y) := by norm_num
    _ ≤ 3 * (volume.real (ball (0 : Pos) 1) *
        (R ^ 3 / 3 + ∫ y in (0 : ℝ)..R, (l + y) ^ (d - 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hrad hμ
    _ = 3 * volume.real (ball (0 : Pos) 1) *
        (R ^ 3 / 3 + ∫ y in (0 : ℝ)..R, (l + y) ^ (d - 1)) := by ring

end RieszChaos.ProofsB
