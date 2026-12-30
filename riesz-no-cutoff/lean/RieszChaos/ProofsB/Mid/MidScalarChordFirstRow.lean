module
public import RieszChaos.ProofsB.Mid.MidScalarChord
public import RieszChaos.ProofsB.Mid.MidChordLIntegral
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- First, rather than second, partner row of the scalar primitive
difference under any translated velocity. -/
theorem mid_scalar_chord_first_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    (p : Phase→Phase→ℝ) (x v t : Pos)
    (hpm : Measurable (Function.uncurry p))
    (hpd : ∀ j,ContDiff ℝ 1 (fun w : Pos=>p (x,w) j))
    (hm : Measurable (fun q : ℝ×Phase=>‖fderiv ℝ (fun w : Pos=>p (x,w) q.2) (v+q.1•t)‖))
    {B K D : ℝ} (hB : 0≤B) (hK : 0≤K) (hD : 0≤D)
    (hpb : ∀ i j,|p i j|≤B)
    (hDb : ∀ w j,‖fderiv ℝ (fun u : Pos=>p (x,u) j) w‖≤K)
    (hDr : ∀ w,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fun u : Pos=>p (x,u) j) w‖ ∂μ≤ENNReal.ofReal D) :
    ∫ j,|p (x,v+t) j-p (x,v) j| ∂μ≤‖t‖*D := by
  let E (l : ℝ) (j : Phase) := ‖fderiv ℝ (fun w : Pos=>p (x,w) j) (v+l•t)‖
  have hrow (l : ℝ) (_ : l∈Ioc (0:ℝ) 1) : (∫⁻ j,ENNReal.ofReal (‖t‖*E l j) ∂μ)≤ENNReal.ofReal (‖t‖*D) := by
    simp_rw [ENNReal.ofReal_mul (norm_nonneg t)]
    have hEm : Measurable (fun j=>ENNReal.ofReal (E l j)) := (hm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [lintegral_const_mul _ hEm]
    have H : ∫⁻ j,ENNReal.ofReal (E l j) ∂μ≤ENNReal.ofReal D := hDr (v+l•t)
    exact mul_le_mul_of_nonneg_left H bot_le
  have H := mid_chord_lintegral_bound (μ:=μ) (fun _=>‖t‖) E measurable_const hm
    (fun _=>norm_nonneg t) (fun l j=>by unfold E; exact norm_nonneg (fderiv ℝ (fun w : Pos=>p (x,w) j) (v+l•t))) hK (fun l j=>hDb _ _) _ hrow
  have hpoint (j : Phase) : |p (x,v+t) j-p (x,v) j|≤‖t‖*(∫ l in (0:ℝ)..1,E l j) := by
    rw [←Real.norm_eq_abs]
    exact mid_scalar_chord_norm_le _ (hpd j) v t
  have H' := (lintegral_mono (μ:=μ) (fun j=>ENNReal.ofReal_le_ofReal (hpoint j))).trans H
  have hm' : Measurable (fun j=>p (x,v+t) j-p (x,v) j) :=
    (hpm.comp (measurable_const.prodMk measurable_id)).sub (hpm.comp (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun j=>|p (x,v+t) j-p (x,v) j|) μ := (integrable_const (2*B)).mono' hm'.abs.aestronglyMeasurable
    (ae_of_all _ fun j=>by rw [Real.norm_eq_abs,abs_abs]; exact (abs_sub _ _).trans (by linarith [hpb (x,v+t) j,hpb (x,v) j]))
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>abs_nonneg _)] at H'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H'
end RieszChaos.ProofsB
