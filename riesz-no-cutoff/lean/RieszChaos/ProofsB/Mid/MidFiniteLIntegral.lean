module
public import RieszChaos.ProofsB.Mid.MidN6Assembly
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
/-- Nonnegative-integral triangle bound for a finite sum of measurable
real terms. This works with unbounded physical force coefficients. -/
theorem mid_finite_lintegral {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Finset I) (F : I→Ω→ℝ) (hF : ∀ i∈S,Measurable (F i)) :
    (∫⁻ Z,ENNReal.ofReal |∑ i∈S,F i Z| ∂μ)≤
      ∑ i∈S,∫⁻ Z,ENNReal.ofReal |F i Z| ∂μ := by
  refine (lintegral_mono (fun Z=>?_)).trans (lintegral_finsetSum S (fun i hi=>(hF i hi).abs.ennreal_ofReal)).le
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>abs_nonneg (F i Z))]
  exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
end RieszChaos.ProofsB
