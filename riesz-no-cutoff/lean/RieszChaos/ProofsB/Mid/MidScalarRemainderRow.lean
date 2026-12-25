module
public import RieszChaos.ProofsB.Mid.MidScalarSecondChordBound
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- The second-order scalar remainder, with every velocity shift
allowed, has the exact L1 partner row from the second derivative
of the primitive. -/
theorem mid_scalar_remainder_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→ℝ) (x v t : Pos)
    (hg : ∀ j,ContDiff ℝ 2 (fun w : Pos=>g (x,w) j))
    (hm : Measurable (fun q : ℝ×Phase=>fderiv ℝ (fderiv ℝ (fun w : Pos=>g (x,w) q.2)) (v+q.1•t)))
    {B R : ℝ} (hB : 0≤B) (hR : 0≤R)
    (hDb : ∀ w j,‖fderiv ℝ (fderiv ℝ (fun u : Pos=>g (x,u) j)) w‖≤B)
    (hDr : ∀ w,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (fun u : Pos=>g (x,u) j)) w‖ ∂μ≤ENNReal.ofReal R) :
    (∫⁻ j,ENNReal.ofReal ‖g (x,v+t) j-g (x,v) j-fderiv ℝ (fun w : Pos=>g (x,w) j) v t‖ ∂μ)
      ≤ENNReal.ofReal (‖t‖^2*R) := by
  let D (l : ℝ) (j : Phase) := ‖fderiv ℝ (fderiv ℝ (fun w : Pos=>g (x,w) j)) (v+l•t)‖
  let Q := ENNReal.ofReal (‖t‖^2*R)
  have hrow (l : ℝ) (_ : l∈Ioc (0:ℝ) 1) : (∫⁻ j,ENNReal.ofReal (‖t‖^2*D l j) ∂μ)≤Q := by
    simp_rw [ENNReal.ofReal_mul (sq_nonneg ‖t‖)]
    have hDm : Measurable (fun j=>ENNReal.ofReal (D l j)) := (hm.comp (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal
    rw [lintegral_const_mul _ hDm]
    unfold Q
    rw [ENNReal.ofReal_mul (sq_nonneg ‖t‖)]
    have H' : (∫⁻ j,ENNReal.ofReal (D l j) ∂μ)≤ENNReal.ofReal R := hDr (v+l•t)
    exact mul_le_mul_of_nonneg_left H' bot_le
  have H := mid_chord_lintegral_bound (μ:=μ) (fun _=>‖t‖^2) D measurable_const hm.norm
    (fun _=>sq_nonneg _) (fun l j=>by unfold D; exact norm_nonneg (fderiv ℝ (fderiv ℝ (fun w : Pos=>g (x,w) j)) (v+l•t))) hB (fun l j=>hDb _ _) Q hrow
  exact (lintegral_mono (fun j=>ENNReal.ofReal_le_ofReal (mid_scalar_second_chord_bound _ (hg j) v t))).trans H
end RieszChaos.ProofsB
