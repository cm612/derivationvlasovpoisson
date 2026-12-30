module

public import RieszChaos.ProofsB.Mid.MidIProjectionVector

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Convert a nonnegative squared-kernel lintegral row to the exact
real row and integrability, with no change of scale. -/
theorem mid_second_row_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p : X→ℝ) (hp : Measurable p) {B : ℝ} (hB : 0≤B)
    (hb : ∫⁻ z,ENNReal.ofReal (p z^2) ∂μ ≤ ENNReal.ofReal B) :
    Integrable (fun z=>p z^2) μ ∧ (∫ z,p z^2 ∂μ)≤B := by
  have hI : Integrable (fun z=>p z^2) μ := by
    refine ⟨(hp.pow_const 2).aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [Real.eNorm_eq_ofReal_abs]
    have he (z : X) : |p z^2|=p z^2 := abs_of_nonneg (sq_nonneg _)
    simp_rw [he]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI,(ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>sq_nonneg _)]

end RieszChaos.ProofsB
