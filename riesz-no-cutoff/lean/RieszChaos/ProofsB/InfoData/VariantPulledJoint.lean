module
public import RieszChaos.ProofsB.InfoData.VariantKernelCentred

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- Joint measurability of the exact pulled-back variant generator. -/
theorem w1_variant_pulled_joint {α ρ : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hρ : 0≤ρ)
    {Φ : ℝ→ℝ→Phase→Phase}
    (hΦc : Continuous (fun p : ℝ×Phase=>Φ p.1 0 p.2))
    (hsc : Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2))
    (hEc : Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ f p.1 p.2)) :
    Measurable (fun p : ℝ×(Phase×Phase)=>w1VariantPulledKernel α ρ χ f Φ p.1 p.2.1 p.2.2) := by
  have hz : Continuous (fun p : ℝ×(Phase×Phase)=>Φ p.1 0 p.2.1) :=
    hΦc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hw : Continuous (fun p : ℝ×(Phase×Phase)=>Φ p.1 0 p.2.2) :=
    hΦc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  unfold w1VariantPulledKernel w1VariantLinearisedKernel position
  exact (hsc.comp (continuous_fst.prodMk hz)).measurable.inner
    (((w1_variant_kernel_measurable α ρ χ hχ hα hρ).comp (hz.fst.sub hw.fst).measurable).sub
      (hEc.comp (continuous_fst.prodMk hz.fst)).measurable)

theorem w1_variant_pulled_centred {α ρ t : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase}
    (hpush : MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hemb : MeasurableEmbedding (Φ t 0))
    (hcent : IsSeparatelyCentredKernel (vlasovMeasure f t) (w1VariantLinearisedKernel α ρ χ f t)) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (w1VariantPulledKernel α ρ χ f Φ t) := by
  refine ⟨fun z=>?_,fun w=>?_⟩
  · change (∫ w,w1VariantLinearisedKernel α ρ χ f t (Φ t 0 z) (Φ t 0 w) ∂(vlasovMeasure f 0))=0
    rw [hpush.integral_comp hemb (fun w=>w1VariantLinearisedKernel α ρ χ f t (Φ t 0 z) w)]
    exact hcent.1 _
  · change (∫ z,w1VariantLinearisedKernel α ρ χ f t (Φ t 0 z) (Φ t 0 w) ∂(vlasovMeasure f 0))=0
    rw [hpush.integral_comp hemb (fun z=>w1VariantLinearisedKernel α ρ χ f t z (Φ t 0 w))]
    exact hcent.2 _

end RieszChaos.ProofsB
