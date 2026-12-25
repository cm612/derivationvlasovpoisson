module

public import RieszChaos.ProofsB.Mid.MidShiftProduct
public import RieszChaos.ProofsB.Mid.MidDominatedProjection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

/-- N4 double projection: the simultaneous translation is removed at
bounded cost in the original product law, then the enlarged weight is
integrated in k and the derivative first row in i. Both factors retain
their exact first-row scales. -/
theorem mid_double_projection_majorant {α T : ℝ} {f : ℝ→Phase→ℝ}
    (h : StrongProfile α T f) :
    ∃ C : ℝ,0<C ∧ ∀ s∈profileTimeInterval T,
      ∀ δ : Phase×Phase→Pos,Measurable δ→
      (∀ x x' w : Pos,LipschitzWith (1/2 : ℝ≥0) (fun v=>δ ((x,v),(x',v+w))))→
      (∀ p,‖δ p‖≤1)→
      ∀ A : Phase×Phase→ℝ≥0∞,Measurable A→
      ∀ D : Phase→ℝ≥0∞,Measurable D→
      ∀ L R : ℝ≥0∞,
      (∀ i,∫⁻ k,A (i,k) ∂(vlasovMeasure f s)≤L)→
      (∫⁻ i,D i ∂(vlasovMeasure f s)≤R)→
      ∀ V : Phase×Phase→ℝ≥0∞,
      (∀ p,V p≤A ((p.1.1,p.1.2+δ p),(p.2.1,p.2.2+δ p))*D (p.1.1,p.1.2+δ p))→
      ∫⁻ p,V p ∂((vlasovMeasure f s).prod (vlasovMeasure f s))≤ENNReal.ofReal C*L*R := by
  obtain ⟨C,hC,H⟩ := mid_common_translation_product h
  refine ⟨C,hC,?_⟩
  intro s hs δ hδ hδlip hδb A hAm D hDm L R hA hD V hV
  let μ := vlasovMeasure f s
  let F := fun p : Phase×Phase=>A p*D p.1
  have hFm : Measurable F := hAm.mul (hDm.comp measurable_fst)
  have hrow (i : Phase) : (∫⁻ k,F (i,k) ∂μ)≤L*D i := by
    change (∫⁻ k,A (i,k)*D i ∂μ)≤_
    have hm : Measurable (fun k : Phase=>A (i,k)) := hAm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hm]
    exact mul_le_mul_of_nonneg_right (hA i) bot_le
  have hF : (∫⁻ p,F p ∂(μ.prod μ))≤L*R := by
    rw [lintegral_prod _ hFm.aemeasurable]
    refine (lintegral_mono hrow).trans ?_
    rw [lintegral_const_mul _ hDm]
    exact mul_le_mul_of_nonneg_left hD bot_le
  calc
    ∫⁻ p,V p ∂(μ.prod μ) ≤ ∫⁻ p,F ((p.1.1,p.1.2+δ p),(p.2.1,p.2.2+δ p)) ∂(μ.prod μ) := lintegral_mono hV
    _ ≤ ENNReal.ofReal C*(∫⁻ p,F p ∂(μ.prod μ)) := H s hs δ hδ hδlip hδb F hFm
    _ ≤ ENNReal.ofReal C*(L*R) := mul_le_mul_of_nonneg_left hF bot_le
    _ = _ := by rw [mul_assoc]

end RieszChaos.ProofsB
