module
public import ChaosF.Level1.Proofs.LineOccupation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set

/-- Occupation for one real projection with a positive derivative. -/
theorem pi_projection_occupation (ε w a b : ℝ) (hε : 0 < ε) (hw : 0 < w) (hab : a ≤ b)
    (g g' : ℝ → ℝ) (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hc : ContinuousOn g' (Icc a b)) (hmono : ∀ t ∈ Icc a b, w ≤ g' t) :
    ∫ t in Icc a b, (1 + |g t| / ε) ^ (-(2 : ℝ)) ≤ 2 * ε / w := by
  let F : ℝ → ℝ := fun x => (1 + |x| / ε) ^ (-(2 : ℝ))
  have hF : Continuous F := by
    apply Continuous.rpow_const (by fun_prop)
    intro x
    left
    positivity
  have hg : ContinuousOn g (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hFc : ContinuousOn (F ∘ g) (Icc a b) := hF.comp_continuousOn hg
  have hgmono : MonotoneOn g (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hg
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact hw.le.trans (hmono t (interior_subset ht))
  have hgab : g a ≤ g b := hgmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  have hadd : (∫ t in a..b, (F ∘ g) t * g' t) = ∫ x in g a..g b, F x := by
    apply intervalIntegral.integral_comp_mul_deriv
    · simpa [uIcc_of_le hab] using hd
    · rwa [uIcc_of_le hab]
    · exact hF
  have hrow : (∫ x in g a..g b, F x) ≤ 2 * ε := by
    rw [intervalIntegral.integral_of_le hgab, ← integral_Icc_eq_integral_Ioc]
    have hh := line_occupation_integral_proof ε hε (0 : ℝ) (1 : ℝ) one_ne_zero (g a) (g b)
    simpa [F,Real.norm_eq_abs] using hh
  have hmono' : w * (∫ t in a..b, (F ∘ g) t) ≤ ∫ t in a..b, (F ∘ g) t * g' t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab
    · exact ((continuousOn_const.mul hFc).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    · exact ((hFc.mul hc).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    · intro t ht
      rw [mul_comm w]
      exact mul_le_mul_of_nonneg_left (hmono t ht) (Real.rpow_nonneg (by positivity) _)
  change (∫ t in Icc a b, (F ∘ g) t) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, le_div_iff₀ hw, mul_comm]
  exact hmono'.trans (hadd ▸ hrow)
end ChaosF.Proofs
