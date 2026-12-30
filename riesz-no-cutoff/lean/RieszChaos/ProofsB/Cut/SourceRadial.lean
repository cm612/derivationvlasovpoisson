module

public import RieszChaos.ProofsB.Cut.SourceKernel
public import RieszChaos.ProofsB.S5.Counterexample.GaussFieldIntegrals

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- Squaring the source radial kernel on its annulus gives the
inner-radius power required by the source norm. -/
theorem cut_source_radial_square {a R d : ℝ} (ha : 0 < a) (hab : a < 2 * R)
    (hd : d < 1 / 2) :
    (∫⁻ y : Pos, (({y : Pos | a < ‖y‖} : Set Pos).indicator (cut_tree_radial R d) y)^2) ≤
      ENNReal.ofReal ((4 * Real.pi / (1 - 2*d)) * a ^ (-1+2*d)) := by
  let S := {y : Pos | a < ‖y‖ ∧ ‖y‖ < 2 * R}
  have hm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)
  have hr (y : Pos) :
      (({y : Pos | a < ‖y‖} : Set Pos).indicator (cut_tree_radial R d) y)^2 =
        S.indicator (fun y => ENNReal.ofReal (‖y‖ ^ (-(4-2*d)))) y := by
    by_cases h₁ : a < ‖y‖
    · by_cases h₂ : ‖y‖ < 2 * R
      · have hy : y ∈ S := ⟨h₁,h₂⟩
        have hyb : y ∈ Metric.ball (0 : Pos) (2 * R) := by
          simpa only [Metric.mem_ball, dist_zero_right] using h₂
        unfold cut_tree_radial
        rw [indicator_of_mem h₁, indicator_of_mem hyb, indicator_of_mem hy,
          ← ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul_natCast (norm_nonneg _)]
        congr 2
        norm_num
        ring
      · have hy : y ∉ S := fun h => h₂ h.2
        have hyb : y ∉ Metric.ball (0 : Pos) (2 * R) := by
          simpa only [Metric.mem_ball, dist_zero_right] using h₂
        unfold cut_tree_radial
        rw [indicator_of_mem h₁, indicator_of_notMem hyb, indicator_of_notMem hy, zero_pow (by norm_num)]
    · have hy : y ∉ S := fun h => h₁ h.1
      rw [indicator_of_notMem h₁, indicator_of_notMem hy, zero_pow (by norm_num)]
  simp_rw [hr]
  rw [lintegral_indicator hm]
  have hSball : S ⊆ Metric.ball (0 : Pos) (2 * R) := fun _ hy => by
    simpa only [Metric.mem_ball, dist_zero_right] using hy.2
  have hSf : (volume : Measure Pos) S < ⊤ :=
    (measure_mono hSball).trans_lt measure_ball_lt_top
  let _ : IsFiniteMeasure ((volume : Measure Pos).restrict S) := ⟨by simpa using hSf⟩
  have hi : Integrable (fun y : Pos => ‖y‖ ^ (-(4-2*d))) (volume.restrict S) := by
    refine (integrable_const (a ^ (-(4-2*d)))).mono'
      (measurable_norm.pow_const _).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hm).2 (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos ha hy.1.le (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  change ENNReal.ofReal (∫ y in {y : Pos | a < ‖y‖ ∧ ‖y‖ < 2*R}, ‖y‖ ^ (-(4-2*d))) ≤ _
  rw [S5Counterexample.integral_annulus_rpow_norm_gt_three (by linarith : 3 < 4-2*d) ha hab,
    show (3 : ℝ) - (4 - 2*d) = -1+2*d by ring]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 < 1 - 2*d := by linarith
  rw [show -1+2*d = -(1-2*d) by ring, div_neg, ← neg_div, ← mul_neg, neg_sub]
  have hpos : 0 ≤ (2*R) ^ (-(1-2*d)) := Real.rpow_nonneg (by linarith) _
  calc
    _ ≤ 4 * Real.pi * a ^ (-(1-2*d)) / (1-2*d) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ hpos) (by positivity)) hp.le
    _ = _ := by ring

end RieszChaos.ProofsB
