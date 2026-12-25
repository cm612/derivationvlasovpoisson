module
public import RepulsiveChaos.Stress.Rest.DirectionVariation

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord StressRest

/-- Quadratic form changes only with the unoriented direction. -/
theorem hess_direction_abs_le (A : Pos →L[ℝ] Pos) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hA : ‖A‖ ≤ Cs) (v w : Pos) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |inner ℝ v (A v)-inner ℝ w (A w)| ≤ 4*Cs*crossNorm v w := by
  have hb (x y : Pos) : |inner ℝ x (A y)| ≤ Cs*‖x‖*‖y‖ := by
    calc
      _ ≤ ‖x‖*‖A y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖*(Cs*‖y‖) := mul_le_mul_of_nonneg_left
        ((A.le_opNorm y).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hp (x : Pos) (hx : ‖x‖ = 1) (hi : 0 ≤ inner ℝ v x) :
      |inner ℝ v (A v)-inner ℝ x (A x)| ≤ 4*Cs*crossNorm v x := by
    have he : inner ℝ v (A v)-inner ℝ x (A x) =
        inner ℝ v (A (v-x)) + inner ℝ (v-x) (A x) := by
      rw [map_sub,inner_sub_right,inner_sub_left]
      ring
    rw [he]
    have h1 := hb v (v-x)
    have h2 := hb (v-x) x
    rw [hv,mul_one] at h1
    rw [hx,mul_one] at h2
    calc
      _ ≤ |inner ℝ v (A (v-x))|+|inner ℝ (v-x) (A x)| := abs_add_le _ _
      _ ≤ 2*Cs*‖v-x‖ := by linarith
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (direction_dist_nonneg_inner v x hv hx hi)
          (show 0 ≤ 2*Cs by positivity)
        linarith
  by_cases h : 0 ≤ inner ℝ v w
  · exact hp w hw h
  · have h' : 0 ≤ inner ℝ v (-w) := by rw [inner_neg_right]; linarith
    simpa [crossNorm_neg_right,inner_neg_left,inner_neg_right] using hp (-w) (by simpa using hw) h'

end RepulsiveChaos
