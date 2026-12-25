module
public import RieszChaos.ProofsB.InfoData.VariantActualPropagator
public import RieszChaos.ProofsB.InfoData.VariantS4Duhamel
public import RieszChaos.ProofsB.InfoData.VariantPulledJoint
public import RieszChaos.ProofsB.InfoGram.BoundedSpatialPotential

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal

/-- Uniform potential row bound for the true N-dependent singular
force, from its spatial density and unit mass only. -/
theorem w1_variant_actual_potential_row {α ρ T t : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hf : IsVariantClassicalVlasovOn α ρ χ T f) (ht : t∈fixedTimeInterval T)
    (hp : ∀ z,0<f t z) (hm : Measurable (f t))
    [IsProbabilityMeasure (vlasovMeasure f t)] {F : ℝ} (hF : 0≤F)
    (hcap : ∀ x,spatialDensity f t x≤F) (x : Pos) :
    ∫⁻ w : Phase,ENNReal.ofReal ‖variantKernel α ρ χ (x-w.1)‖ ∂(vlasovMeasure f t)≤
    ENNReal.ofReal (F*(4*Real.pi)+2) := by
  let μ := vlasovMeasure f t
  let dens := spatialDensity f t
  have hρ0 (x : Pos) : 0≤dens x := integral_nonneg fun v=>(hp (x,v)).le
  have hρi : Integrable dens := (hf.integrable t ht).integral_prod_left
  have hρm : Measurable dens := hm.stronglyMeasurable.integral_prod_right' (ν:=volume) |>.measurable
  have hsp (G : Pos→ENNReal) (hG : Measurable G) :
      (∫⁻ z : Phase,G z.1 ∂μ)=∫⁻ x : Pos,G x*ENNReal.ofReal (dens x) := by
    change (∫⁻ z : Phase,G (position z) ∂oneParticleMeasure (f t))=_
    rw [w1_lintegral_position_density hm hG]
    apply lintegral_congr
    intro x
    rw [←ofReal_integral_eq_lintegral_ofReal (hf.spatialDensity_integrable t ht x)
      (ae_of_all _ fun v=>(hp (x,v)).le)]
    rfl
  have hρMass : (∫ x,dens x)=1 := by
    have H := hsp (fun _=>1) measurable_const
    change (∫⁻ _ : Phase,(1:ENNReal) ∂μ)=_ at H
    rw [lintegral_const,measure_univ,mul_one] at H
    simp only [one_mul] at H
    rw [←ofReal_integral_eq_lintegral_ofReal hρi (ae_of_all _ hρ0)] at H
    exact ENNReal.ofReal_eq_one.mp H.symm
  let G (y : Pos) := ‖x-y‖^(-(2:ℝ))+1
  have hG : Measurable G := by unfold G; fun_prop
  have hG0 (y : Pos) : 0≤G y := by unfold G; positivity
  have hdom (y : Pos) : ‖variantKernel α ρ χ (x-y)‖≤G y := by
    have H := w1_variant_kernel_dom α ρ χ hχ hα hρ (x-y)
    by_cases he : x-y=0
    · simpa [G,he,rieszKernel_zero] using H 
    · unfold G
      rw [norm_rieszKernel 2 he] at H
      exact H
  obtain ⟨hI,hBd⟩ := infoGram_bounded_spatial_potential dens hρm hρ0 hρi hρMass hF hcap x
  have hi : Integrable (fun y=>G y*dens y) := by
    have H := hI.add hρi
    refine H.congr (ae_of_all _ fun y=>?_ )
    change dens y*‖x-y‖^(-(2:ℝ))+dens y=G y*dens y
    unfold G; ring
  calc
    _≤∫⁻ w : Phase,ENNReal.ofReal (G w.1) ∂μ := lintegral_mono fun w=>ENNReal.ofReal_le_ofReal (hdom w.1)
    _=∫⁻ y : Pos,ENNReal.ofReal (G y)*ENNReal.ofReal (dens y) := hsp _ (ENNReal.measurable_ofReal.comp hG)
    _=ENNReal.ofReal (∫ y:Pos,G y*dens y) := by
      simp_rw [←ENNReal.ofReal_mul (hG0 _)]
      rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y=>mul_nonneg (hG0 y) (hρ0 y))]
    _≤_ := by
      apply ENNReal.ofReal_le_ofReal
      have he : (fun y=>G y*dens y)=(fun y=>dens y*‖x-y‖^(-(2:ℝ))+dens y) := by funext y; unfold G; ring
      rw [he,integral_add hI hρi,hρMass]
      linarith

/-- Construct the actual propagator data, with all row and operator
bounds uniform over admissible singular variants. -/
theorem w1_variant_actual_generator {α ρ T : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hf : IsVariantClassicalVlasovOn α ρ χ T f)
    (hp : ∀ t∈fixedTimeInterval T,∀ z,0<f t z) (hfm : ∀ t∈fixedTimeInterval T,Measurable (f t))
    [IsProbabilityMeasure (vlasovMeasure f 0)] {Φ : ℝ→ℝ→Phase→Phase}
    (hpush : ∀ t∈fixedTimeInterval T,MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hΦc : Continuous (fun p : ℝ×Phase=>Φ p.1 0 p.2))
    (hsc : Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2))
    (hEc : Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ f p.1 p.2))
    {F E B : ℝ} (hF : 0≤F) (hE : 0≤E) (hB : 0≤B)
    (hcap : ∀ t∈fixedTimeInterval T,∀ x,spatialDensity f t x≤F)
    (hfield : ∀ t∈fixedTimeInterval T,∀ x,‖variantRieszField α ρ χ f t x‖≤E)
    (hscore : ∀ t∈fixedTimeInterval T,∀ z,‖velocityScore f t z‖≤B) :
    let Q := B*(F*(4*Real.pi)+2+E)
    ∃ D : W1VariantOperatorData T (vlasovMeasure f 0),
      D.K=w1VariantPulledKernel α ρ χ f Φ ∧
      (∀ t∈fixedTimeInterval T,IsSchurKernel (vlasovMeasure f 0) (D.K t)) ∧
      (∀ t∈fixedTimeInterval T,∀ z,∫⁻ w,‖D.K t z w‖ₑ ∂(vlasovMeasure f 0)≤ENNReal.ofReal Q) ∧
      (∀ t∈fixedTimeInterval T,∀ z,∫⁻ w,‖D.K t w z‖ₑ ∂(vlasovMeasure f 0)≤ENNReal.ofReal Q) ∧
      ∀ t∈fixedTimeInterval T,‖D.Tfam t‖≤Q := by
  intro Q
  have hC : 0≤F*(4*Real.pi)+2 := by positivity
  have hQ : 0≤Q := by unfold Q; positivity
  have hS (t : ℝ) (ht : t∈fixedTimeInterval T) := by
    haveI : IsProbabilityMeasure (vlasovMeasure f t) :=
      ⟨by rw [←(hpush t ht).map_eq,Measure.map_apply (hpush t ht).measurable MeasurableSet.univ,
        Set.preimage_univ,measure_univ]⟩
    exact w1_variant_generator_schur hχ hα.1 hρ (hpush t ht)
      (hsc.comp (continuous_const.prodMk continuous_id)).measurable
      (hEc.comp (continuous_const.prodMk continuous_id)).measurable
      hB hE hC (hscore t ht) (hfield t ht)
      (w1_variant_actual_potential_row hχ hα hρ hf ht (hp t ht) (hfm t ht) hF (hcap t ht))
  obtain ⟨G,U,hGcont,hGb,hGU⟩ := w1_variant_actual_propagator hχ hα hρ hpush hΦc hsc hEc hfm
    (fun t ht z=>(hp t ht z).le) hf.spatialDensity_integrable hB hE hF hQ hscore hfield hcap
    (fun t ht=>(hS t ht).1.measurable) (fun t ht=>(hS t ht).1)
    (fun t ht=>ae_of_all _ (hS t ht).2.1) (fun t ht=>ae_of_all _ (hS t ht).2.2)
  exact ⟨⟨_,G,U,hGcont,hGU⟩,rfl,fun t ht=>(hS t ht).1,
    fun t ht=>(hS t ht).2.1,fun t ht=>(hS t ht).2.2,hGb⟩

end RieszChaos.ProofsB
