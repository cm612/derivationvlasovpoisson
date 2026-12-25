module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.ProbBase

/-! # Section 13, B4: the singular moment `∫ ‖y - c‖^{-2} dμ` is bounded uniformly in the centre `c`.

Used by the sums `Σ_i ‖x_i - x₀‖^{-2}` and `Σ_{i≠j} ‖x_i - x_j‖^{-2}` of `ExteriorStart`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open scoped ENNReal

/-- `u ↦ (‖u‖²)⁻¹` is integrable on the unit ball of `Pos` (Lebesgue measure). -/
lemma pb_inv_sq_ball_lt_top :
    ∫⁻ u : Pos in Metric.ball (0 : Pos) 1, ENNReal.ofReal ((‖u‖ ^ 2)⁻¹) < ⊤ := by
  have hI : IntegrableOn (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (Metric.ball (0 : Pos) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (f := fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))
      (C := 1) (α := 2) (r := 1) (by rw [finrank_euclideanSpace_fin]; norm_num) ?_ ?_ ?_
    · rw [finrank_euclideanSpace_fin]; norm_num
    · refine Filter.Eventually.of_forall fun u => ?_
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
    · exact (by fun_prop : Measurable fun u : Pos => ‖u‖ ^ (-(2 : ℝ))).aestronglyMeasurable
  have hEq : ∀ u : Pos, ENNReal.ofReal ((‖u‖ ^ 2)⁻¹) = ENNReal.ofReal (‖u‖ ^ (-(2 : ℝ))) := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      congr 1
      rw [Real.rpow_neg hn.le, Real.rpow_two, inv_eq_one_div, one_div]
  rw [lintegral_congr hEq]
  exact hI.lintegral_lt_top

end ChaosF.BarrierProofs
