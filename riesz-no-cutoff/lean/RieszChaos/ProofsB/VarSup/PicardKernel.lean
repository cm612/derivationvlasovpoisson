module

public import RieszChaos.ProofsB.VarSup.ScoreMajorant
public import RieszChaos.ProofsB.RadialMoment

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Metric Proofs

theorem varSup_picard_kernel_measurable (α : ℝ) : Measurable (rieszKernel α) :=
  pr_rieszKernel_measurable α

/-- The Riesz singularity is locally integrable and the tail is uniformly bounded against
translates of the integrable spatial weight. -/
theorem varSup_picard_weighted_kernel_integral {α : ℝ} (hα : 2 < α ∧ α < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      Integrable (fun y : Pos => ‖rieszKernel α y‖ * ((1 + ‖x - y‖) ^ 4)⁻¹) ∧
        (∫ y : Pos, ‖rieszKernel α y‖ * ((1 + ‖x - y‖) ^ 4)⁻¹) ≤ C := by
  let w (y : Pos) : ℝ := ((1 + ‖y‖) ^ 4)⁻¹
  have hw (y : Pos) : w y = (1 + ‖y‖) ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  have hwi : Integrable w := by
    rw [show w = _ from funext hw]
    exact integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  have hw0 (y : Pos) : 0 ≤ w y := by unfold w; positivity
  have hw1 (y : Pos) : w y ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y)))
  let B := ball (0 : Pos) 1
  let v (y : Pos) := ‖y‖ ^ (-α)
  let near := B.indicator v
  have hvi : IntegrableOn v B := by
    refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos))
      (α := α) (C := 1) (by simp) (by simpa using hα.2) ?_ ?_
    · exact ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), one_mul]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  have hnear : Integrable near := (integrable_indicator_iff measurableSet_ball).mpr hvi
  have hlocal : (∫ y, near y) = 4 * Real.pi / (3 - α) := by
    rw [integral_indicator measurableSet_ball]
    exact M15.radial_ball_integral hα.2
  refine ⟨4 * Real.pi / (3 - α) + ∫ y, w y,
    add_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hα.2.le))
      (integral_nonneg hw0), fun x => ?_⟩
  have hrev (y : Pos) : w (x - y) = w (y - x) := by
    unfold w
    rw [norm_sub_rev]
  simp_rw [show (fun y : Pos => ‖rieszKernel α y‖ * ((1 + ‖x - y‖) ^ 4)⁻¹) =
    (fun y : Pos => ‖rieszKernel α y‖ * w (y - x)) by
      funext y
      exact congrArg (‖rieszKernel α y‖ * ·) (hrev y)]
  let product (y : Pos) := ‖rieszKernel α y‖ * w (y - x)
  have hprod0 (y : Pos) : 0 ≤ product y := mul_nonneg (norm_nonneg _) (hw0 _)
  have hprodmeas : Measurable product := by
    refine (varSup_picard_kernel_measurable α).norm.mul ?_
    rw [show w = _ from funext hw]
    exact ((measurable_const.add (measurable_id.sub_const x).norm).pow_const _)
  have hdom (y : Pos) : product y ≤ near y + w (y - x) := by
    have hn := pr_norm_riesz_le (show IsRieszExponent α from ⟨by linarith [hα.1], hα.2⟩) y
    by_cases hy : y ∈ B
    · change ‖rieszKernel α y‖ * w (y - x) ≤ B.indicator v y + w (y - x)
      rw [Set.indicator_of_mem hy]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (hw1 _)).trans hn).trans
        (le_add_of_nonneg_right (hw0 _))
    · change ‖rieszKernel α y‖ * w (y - x) ≤ B.indicator v y + w (y - x)
      rw [Set.indicator_of_notMem hy, zero_add]
      have hy1 : 1 ≤ ‖y‖ := by simpa [B, mem_ball, dist_zero_right] using hy
      exact mul_le_of_le_one_left (hw0 _)
        (hn.trans (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith [hα.1])))
  have hshift := hwi.comp_sub_right x
  have hp : Integrable product := (hnear.add hshift).mono' hprodmeas.aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_of_nonneg (hprod0 y)).trans_le (hdom y))
  refine ⟨hp, (integral_mono hp (hnear.add hshift) hdom).trans_eq ?_⟩
  change (∫ y, near y + w (y - x)) = _
  rw [integral_add hnear hshift, integral_sub_right_eq_self w x, hlocal]

end RieszChaos.ProofsB
