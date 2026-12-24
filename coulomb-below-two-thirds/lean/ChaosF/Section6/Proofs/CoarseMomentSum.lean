module
public import ChaosF.Section6.Proofs.CoarseFourthOccupation
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- Finite Minkowski estimate directly for nonnegative measurable functions
and integer moments, with a common scale factor. -/
theorem coarse_moment_sum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Finset ι)
    (p : ℕ) (hp : 1 ≤ p) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ S, Measurable (f i))
    (K : ℝ≥0∞) (a : ι → ℝ≥0∞)
    (hM : ∀ i ∈ S, ∫⁻ x, (f i x)^p ∂μ ≤ K*(a i)^p) :
    ∫⁻ x, (∑ i ∈ S, f i x)^p ∂μ ≤ K*(∑ i ∈ S, a i)^p := by
  classical
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hb : ∀ i ∈ S, eLpNorm' (f i) p μ ≤ K^(1/(p:ℝ))*a i := by
    intro i hi
    rw [eLpNorm'_eq_lintegral_eNorm]
    simp only [eNorm_eq_self,ENNReal.rpow_natCast]
    refine (ENNReal.rpow_le_rpow (hM i hi) (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,mul_one_div_cancel hp'.ne',ENNReal.rpow_one]
  have hsum : eLpNorm' (∑ i ∈ S, f i) p μ ≤ K^(1/(p:ℝ))*(∑ i ∈ S, a i) := by
    have h := eLpNorm'_sum_le (q := (p:ℝ)) (μ := μ) (f := f) (s := S) (fun i hi => (hf i hi).aestronglyMeasurable) (by exact_mod_cast hp)
    refine h.trans ((Finset.sum_le_sum hb).trans_eq ?_)
    rw [Finset.mul_sum]
  have he : (∫⁻ x, (∑ i ∈ S, f i x)^p ∂μ) =
      (eLpNorm' (∑ i ∈ S, f i) p μ)^(p:ℝ) := by
    rw [←lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp']
    simp only [Finset.sum_apply,eNorm_eq_self,ENNReal.rpow_natCast]
  rw [he]
  refine (ENNReal.rpow_le_rpow hsum hp'.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le,←ENNReal.rpow_mul,one_div_mul_cancel hp'.ne',ENNReal.rpow_one,ENNReal.rpow_natCast]

end ChaosF.Proofs
