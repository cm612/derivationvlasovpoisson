module

public import RieszChaos.ProofsB.Mid.MidPhysicalCommonMajorant

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Change the common velocity variables, then factor the two rows.
The exact input is the checked product-measure cost; no need to
repeat the Lipschitz proof at each use. -/
theorem mid_common_weight_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    (Tshift : Phase×Phase→Phase×Phase) (E : ℝ≥0∞)
    (hT : ∀ H : Phase×Phase→ℝ≥0∞,Measurable H→
      (∫⁻ p,H (Tshift p) ∂(μ.prod μ))≤E*(∫⁻ p,H p ∂(μ.prod μ)))
    (A : Phase×Phase→ℝ≥0∞) (D : Phase→ℝ≥0∞) (hA : Measurable A) (hD : Measurable D)
    (L M : ℝ≥0∞) (hrowA : ∀ i,∫⁻ k,A (i,k) ∂μ≤L) (hrowD : ∫⁻ i,D i ∂μ≤M)
    (F : Phase×Phase→ℝ≥0∞)
    (hdom : ∀ q,F q≤A (Tshift q)*D (Tshift q).1) :
    (∫⁻ q,F q ∂(μ.prod μ))≤E*L*M := by
  let G (q : Phase×Phase) := A q*D q.1
  have hG : Measurable G := hA.mul (hD.comp measurable_fst)
  have hb : (∫⁻ q,G q ∂(μ.prod μ))≤L*M := by
    rw [lintegral_prod _ hG.aemeasurable]
    have hrow (i : Phase) : ∫⁻ k,G (i,k) ∂μ≤L*D i := by
      change (∫⁻ k,A (i,k)*D i ∂μ)≤_
      have hm : Measurable (fun k : Phase=>A (i,k)) := hA.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const _ hm]
      exact mul_le_mul_of_nonneg_right (hrowA i) bot_le
    refine (lintegral_mono hrow).trans ?_
    rw [lintegral_const_mul _ hD]
    exact mul_le_mul_of_nonneg_left hrowD bot_le
  calc
    _ ≤ ∫⁻ q,G (Tshift q) ∂(μ.prod μ) := lintegral_mono hdom
    _ ≤ E*(∫⁻ q,G q ∂(μ.prod μ)) := hT G hG
    _ ≤ E*(L*M) := mul_le_mul_of_nonneg_left hb bot_le
    _ = _ := by rw [mul_assoc]

end RieszChaos.ProofsB
