module
public import RieszChaos.ProofsB.InfoData.VariantS4Endpoint

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

theorem w1_variant_comp_bound_of_phys {α ρ : ℝ} {χ : ℝ→ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} {s : ℝ}
    (hmp : MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s))
    (emb : MeasurableEmbedding (Φ s 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hphys_hs : IsHilbertSchmidtKernel (vlasovMeasure f s) (schatten4PhysMajorant C))
    (hphys_comp : ∀ᵐ p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)),
      ∫⁻ w, ‖w1VariantLinearisedKernel α ρ χ f s w p.1 * w1VariantLinearisedKernel α ρ χ f s w p.2‖ₑ
          ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal (schatten4PhysMajorant C p.1 p.2)) :
    Schatten4CompBound (vlasovMeasure f 0) (w1VariantPulledKernel α ρ χ f Φ s)
      (schatten4EndpointMajorant Φ s C) := by
  have hmp2 : MeasurePreserving (Prod.map (Φ s 0) (Φ s 0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    hmp.prod hmp
  have hA_hs : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (schatten4EndpointMajorant Φ s C) := by
    have hcomp := hphys_hs.comp_measurePreserving hmp2
    have hfun : Function.uncurry (schatten4EndpointMajorant Φ s C) =
        Function.uncurry (schatten4PhysMajorant C) ∘
          Prod.map (Φ s 0) (Φ s 0) := by
      funext p
      rfl
    simpa only [IsHilbertSchmidtKernel, hfun] using hcomp
  refine ⟨hA_hs, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun p =>
      schatten4EndpointMajorant_nonneg hC p.1 p.2
  · -- transport the physical a.e. bound through `Φ s 0 × Φ s 0`
    have hpull : ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        ∫⁻ w, ‖w1VariantLinearisedKernel α ρ χ f s w (Φ s 0 p.1) *
            w1VariantLinearisedKernel α ρ χ f s w (Φ s 0 p.2)‖ₑ ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (schatten4PhysMajorant C (Φ s 0 p.1) (Φ s 0 p.2)) :=
      hmp2.quasiMeasurePreserving.ae hphys_comp
    filter_upwards [hpull] with p hp
    have hlin : ∫⁻ w, ‖w1VariantPulledKernel α ρ χ f Φ s w p.1 *
          w1VariantPulledKernel α ρ χ f Φ s w p.2‖ₑ ∂(vlasovMeasure f 0) =
        ∫⁻ w, ‖w1VariantLinearisedKernel α ρ χ f s w (Φ s 0 p.1) *
            w1VariantLinearisedKernel α ρ χ f s w (Φ s 0 p.2)‖ₑ ∂(vlasovMeasure f s) := by
      have hEq : (fun w : Phase => ‖w1VariantPulledKernel α ρ χ f Φ s w p.1 *
            w1VariantPulledKernel α ρ χ f Φ s w p.2‖ₑ) =
          (fun w : Phase => ‖w1VariantLinearisedKernel α ρ χ f s w (Φ s 0 p.1) *
            w1VariantLinearisedKernel α ρ χ f s w (Φ s 0 p.2)‖ₑ) ∘ (Φ s 0) := by
        funext w
        rfl
      rw [hEq]
      exact hmp.lintegral_comp_emb emb
        (fun w : Phase => ‖w1VariantLinearisedKernel α ρ χ f s w (Φ s 0 p.1) *
          w1VariantLinearisedKernel α ρ χ f s w (Φ s 0 p.2)‖ₑ)
    rw [hlin]
    simpa [schatten4EndpointMajorant, schatten4PhysMajorant] using hp

theorem w1_variant_endpoint_norm_eq {f : ℝ → Phase → ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} {s : ℝ}
    (hmp : MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s))
    (emb : MeasurableEmbedding (Φ s 0)) (C : ℝ) :
    kernelHSNorm (vlasovMeasure f 0) (schatten4EndpointMajorant Φ s C) =
      kernelHSNorm (vlasovMeasure f s) (schatten4PhysMajorant C) := by
  have hmp2 : MeasurePreserving (Prod.map (Φ s 0) (Φ s 0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    hmp.prod hmp
  have emb2 : MeasurableEmbedding (Prod.map (Φ s 0) (Φ s 0)) :=
    MeasurableEmbedding.prodMap emb emb
  have hsq : kernelHSNormSq (vlasovMeasure f 0) (schatten4EndpointMajorant Φ s C) =
      kernelHSNormSq (vlasovMeasure f s) (schatten4PhysMajorant C) := by
    unfold kernelHSNormSq
    have hcomp := hmp2.integral_comp emb2
      (fun p : Phase × Phase => (schatten4PhysMajorant C p.1 p.2) ^ 2)
    simpa [schatten4EndpointMajorant, Function.comp_def, Prod.map] using hcomp
  rw [kernelHSNorm, kernelHSNorm, hsq]
/-- The actual singular variant generator belongs to Schatten four,
with norm fixed by the physical composition majorant. -/
theorem w1_variant_schatten4 {α ρ T : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hf : IsVariantClassicalVlasovOn α ρ χ T f) {s : ℝ} (hs : s∈fixedTimeInterval T)
    (hp : ∀ z,0<f s z) (hfm : Measurable (f s))
    [IsProbabilityMeasure (vlasovMeasure f s)] [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ→ℝ→Phase→Phase}
    (hpush : MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s))
    (hemb : MeasurableEmbedding (Φ s 0))
    {F E B : ℝ} (hF : 0≤F) (hE : 0≤E) (hB : 0≤B)
    (hcap : ∀ x,|spatialDensity f s x|≤F)
    (hfield : ∀ x,‖variantRieszField α ρ χ f s x‖≤E)
    (hscore : ∀ z,‖velocityScore f s z‖≤B)
    (hS : IsSchurKernel (vlasovMeasure f 0) (w1VariantPulledKernel α ρ χ f Φ s))
    (A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
    (hA : RepresentsIntegralOperator (w1VariantPulledKernel α ρ χ f Φ s) A) :
    let C := (B*(1+E))^2*(F*(72*Real.pi)+2*(F*(4*Real.pi)+1)+1)
    ∃ h : IsSchatten4 A,schatten4Norm A h≤Real.sqrt (Real.sqrt (2*C^2*(F*(4*Real.pi)+2))) := by
  intro C
  have hC : 0≤C := by unfold C; positivity [Real.pi_pos]
  obtain ⟨hHS,hNorm⟩ := w1_variant_s4_endpoint hf hs hp hfm hF hC hcap
  have hComp := w1_variant_comp_bound_of_phys hpush hemb hC hHS
    (w1_variant_physical_comp hχ hα hρ hf hs hp hfm hF hE hB hcap hfield hscore)
  let hSdata : Schatten4SchurData (vlasovMeasure f 0) (w1VariantPulledKernel α ρ χ f Φ s) :=
    ⟨hS.measurable,hS.row,hS.column⟩
  obtain ⟨h,hb⟩ := isSchatten4_of_compBound hSdata hComp hA
  refine ⟨h,?_⟩
  have hsq := (hb h).trans (le_of_eq (w1_variant_endpoint_norm_eq hpush hemb C))
  have hh := Real.sqrt_le_sqrt (hsq.trans hNorm)
  rwa [Real.sqrt_sq (schatten4Norm_nonneg _ _)] at hh

end RieszChaos.ProofsB
