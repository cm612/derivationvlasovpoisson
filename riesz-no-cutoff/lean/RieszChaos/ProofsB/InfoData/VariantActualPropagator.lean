module
public import RieszChaos.ProofsB.InfoData.VariantActualOperatorContinuity
public import RieszChaos.Proofs.Propagator

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal

/-- The genuine singular variant kernel generates a short-time propagator
on the fixed initial Hilbert space. No regularized kernel in the output. -/
theorem w1_variant_actual_propagator {α ρ T : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    {Φ : ℝ → ℝ → Phase → Phase} [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hpush : ∀ t∈fixedTimeInterval T,MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hΦc : Continuous (fun p : ℝ×Phase=>Φ p.1 0 p.2))
    (hsc : Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2))
    (hEc : Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ f p.1 p.2))
    (hfm : ∀ t∈fixedTimeInterval T,Measurable (f t))
    (hfp : ∀ t∈fixedTimeInterval T,∀ z,0≤f t z)
    (hfI : ∀ t∈fixedTimeInterval T,∀ x : Pos,Integrable (fun v : Pos=>f t (x,v)))
    {B E F C : ℝ} (hB : 0≤B) (hE : 0≤E) (hF : 0≤F) (hC : 0≤C)
    (hscore : ∀ t∈fixedTimeInterval T,∀ z,‖velocityScore f t z‖≤B)
    (hfield : ∀ t∈fixedTimeInterval T,∀ x,‖variantRieszField α ρ χ f t x‖≤E)
    (hcap : ∀ t∈fixedTimeInterval T,∀ x,spatialDensity f t x≤F)
    (hK : ∀ t∈fixedTimeInterval T,Measurable (Function.uncurry (w1VariantPulledKernel α ρ χ f Φ t)))
    (hSchur : ∀ t∈fixedTimeInterval T,IsSchurKernel (vlasovMeasure f 0) (w1VariantPulledKernel α ρ χ f Φ t))
    (hrow : ∀ t∈fixedTimeInterval T,∀ᵐ z ∂vlasovMeasure f 0,
      ∫⁻ w,‖w1VariantPulledKernel α ρ χ f Φ t z w‖ₑ ∂vlasovMeasure f 0≤ENNReal.ofReal C)
    (hcol : ∀ t∈fixedTimeInterval T,∀ᵐ z ∂vlasovMeasure f 0,
      ∫⁻ w,‖w1VariantPulledKernel α ρ χ f Φ t w z‖ₑ ∂vlasovMeasure f 0≤ENNReal.ofReal C) :
    ∃ (A : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
      (U : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))),
      ContinuousOn A (fixedTimeInterval T) ∧
      (∀ t∈fixedTimeInterval T,‖A t‖≤C) ∧
      IsLinearisedPropagator (fixedTimeInterval T) (w1VariantPulledKernel α ρ χ f Φ) A U := by
  obtain ⟨A,hA,hAb⟩ := w1_variant_operator_family (w1VariantPulledKernel α ρ χ f Φ) C hC hK hrow hcol
  have hc := w1_variant_actual_operator_continuity hχ hα hρ hpush hΦc hsc hEc hfm hfp hfI
    hB hE hF hscore hfield hcap A hA hSchur
  obtain ⟨U,hU⟩ := exists_isLinearisedPropagator_proof hA hc
  exact ⟨A,U,hc,hAb,hU⟩

end RieszChaos.ProofsB
