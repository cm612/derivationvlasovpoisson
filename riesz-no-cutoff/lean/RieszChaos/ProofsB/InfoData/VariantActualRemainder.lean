module
public import RieszChaos.ProofsB.InfoData.VariantS4Pullback
public import RieszChaos.ProofsB.InfoData.VariantS4Remainder

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped InnerProduct InnerProductSpace RealInnerProductSpace

/-- Uniform true variant covariance error; both powers of the
frequency in the constants are explicit. -/
theorem w1_variant_actual_remainder {α ρ T : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ) (hT : 0≤T)
    (hf : IsVariantClassicalVlasovOn α ρ χ T f)
    (hp : ∀ s∈fixedTimeInterval T,∀ z,0<f s z)
    (hfm : ∀ s∈fixedTimeInterval T,Measurable (f s))
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ→ℝ→Phase→Phase}
    (hpush : ∀ s∈fixedTimeInterval T,MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s))
    (hemb : ∀ s∈fixedTimeInterval T,MeasurableEmbedding (Φ s 0))
    (D : W1VariantOperatorData T (vlasovMeasure f 0))
    (hK : D.K=w1VariantPulledKernel α ρ χ f Φ)
    {F E B Q : ℝ} (hF : 0≤F) (hE : 0≤E) (hB : 0≤B) (hQ : 0≤Q)
    (hcap : ∀ s∈fixedTimeInterval T,∀ x,|spatialDensity f s x|≤F)
    (hfield : ∀ s∈fixedTimeInterval T,∀ x,‖variantRieszField α ρ χ f s x‖≤E)
    (hscore : ∀ s∈fixedTimeInterval T,∀ z,‖velocityScore f s z‖≤B)
    (hS : ∀ s∈fixedTimeInterval T,IsSchurKernel (vlasovMeasure f 0) (D.K s))
    (hG : ∀ s∈fixedTimeInterval T,‖D.Tfam s‖≤Q) :
    let C := (B*(1+E))^2*(F*(72*Real.pi)+2*(F*(4*Real.pi)+1)+1)
    let C4 := Real.sqrt (Real.sqrt (2*C^2*(F*(4*Real.pi)+2)))
    let U := Real.exp (Q*T)
    ∀ t∈fixedTimeInterval T,∃ h : IsHilbertSchmidt (w1VariantAdjointRemainder D t),
      hsNorm (w1VariantAdjointRemainder D t) h≤((C4*U)^2+2*C4*(C4*U))*t^2 := by
  intro C C4 U
  have h4 : ∀ s (hs : s∈fixedTimeInterval T),
      ∃ h : IsSchatten4 (D.Tfam s),schatten4Norm (D.Tfam s) h≤C4 := by
    intro s hs
    haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
      ⟨by rw [←(hpush s hs).map_eq,Measure.map_apply (hpush s hs).measurable MeasurableSet.univ,
        Set.preimage_univ,measure_univ]⟩
    have hRep := D.propagator.represents s hs
    rw [hK] at hRep
    have hS' := hS s hs
    rw [hK] at hS'
    exact w1_variant_schatten4 hχ hα hρ hf hs (hp s hs) (hfm s hs)
      (hpush s hs) (hemb s hs) hF hE hB (hcap s hs) (hfield s hs) (hscore s hs)
      hS' (D.Tfam s) hRep
  classical
  let H4 (s : ℝ) (hs : s∈fixedTimeInterval T) := (h4 s hs).choose
  have Hb4 (s : ℝ) (hs : s∈fixedTimeInterval T) : schatten4Norm (D.Tfam s) (H4 s hs)≤C4 :=
    (h4 s hs).choose_spec
  have h4₀ : 0≤C4 := Real.sqrt_nonneg _
  have hU₀ : 0≤U := Real.exp_nonneg _
  have hU := w1_variant_propagator_norm hQ hT D hG
  obtain ⟨hU4,hU4'⟩ := w1_variant_duhamel_schatten4 D U hU₀ hU C4 h4₀ H4 Hb4
  let SI : W1VariantSchattenInputs D :=
    ⟨C4,h4₀,H4,Hb4,C4*U,mul_nonneg h4₀ hU₀,
      fun t ht=>(hU4 t ht).choose,fun t ht=>(hU4 t ht).choose_spec,
      fun t ht=>(hU4' t ht).choose,fun t ht=>(hU4' t ht).choose_spec⟩
  intro t ht
  obtain ⟨h,hh⟩ := w1_variant_adjoint_remainder_bound D SI ht
  exact ⟨h,hh h⟩

end RieszChaos.ProofsB
