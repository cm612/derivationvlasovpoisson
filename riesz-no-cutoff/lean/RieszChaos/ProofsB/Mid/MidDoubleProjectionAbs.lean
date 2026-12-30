module

public import RieszChaos.ProofsB.Mid.MidDifferenceSingleProjection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Double projection from the pointwise-in-j absolute pair integral.
The translation estimate naturally gives an ENNReal row; this
adapter preserves it exactly in the real second norm. -/
theorem mid_double_projection_of_abs_integral {μ : Measure Phase} [IsProbabilityMeasure μ]
    (V : Phase→Phase→Phase→ℝ)
    (hV : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2))
    {B R : ℝ} (hB : 0≤B) (hR : 0≤R) (hb : ∀ i j k,|V i j k|≤B)
    (hrow : ∀ j,∫⁻ q : Phase×Phase,ENNReal.ofReal |V q.1 j q.2| ∂(μ.prod μ)≤ENNReal.ofReal R) :
    (∫ j,midProjIK μ V j^2 ∂μ)≤R^2 := by
  have hpoint (j : Phase) : |midProjIK μ V j|≤R := by
    let F (q : Phase×Phase) := V q.1 j q.2
    have hFm : Measurable F := hV.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hFI : Integrable F (μ.prod μ) :=
      (integrable_const B).mono' hFm.aestronglyMeasurable (ae_of_all _ fun q=>by rw [Real.norm_eq_abs]; exact hb q.1 j q.2)
    have hI : (∫ q,|F q| ∂(μ.prod μ))≤R := by
      refine (ENNReal.ofReal_le_ofReal_iff hR).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal hFI.abs (ae_of_all _ fun _=>abs_nonneg _)]
      exact hrow j
    have he : midProjIK μ V j=∫ q,F q ∂(μ.prod μ) := by
      rw [integral_prod _ hFI]
      rfl
    rw [he]
    exact abs_integral_le_integral_abs.trans hI
  have H := integral_mono_of_nonneg (μ:=μ) (ae_of_all _ fun j=>sq_nonneg (midProjIK μ V j)) (integrable_const (R^2)) (ae_of_all _ fun j=>by
    change midProjIK μ V j^2≤R^2
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpoint j) 2)
  simpa using H

end RieszChaos.ProofsB
