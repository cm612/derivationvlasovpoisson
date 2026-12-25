module
public import RieszChaos.ProofsB.InfoData.VariantActualGenerator
public import RieszChaos.ProofsB.InfoData.VariantActualRemainder
public import RieszChaos.ProofsB.InfoData.VariantPureCertificate
public import RieszChaos.ProofsB.InfoData.VariantJGridEntry
public import RieszChaos.ProofsB.InfoData.VariantPropagatorSmall

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric
open scoped RealInnerProductSpace

set_option maxHeartbeats 2000000 in
/-- All true-kernel ingredients, the exact nonlinear score evolution,
and the tensor-grid comparison give the actual pure block information. -/
theorem w1_variant_actual_pure_certificate {M N m : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hm : 1 ≤ m)
    {R T t a A D H C B E F Fg f₀ D₀ D₁ : ℝ}
    (hT : 0<T) (ht : t ∈ fixedTimeInterval T) (ha : 0<a) (haA : a<A)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hC : 0 ≤ C) (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hR : 0 ≤ R) (hFg : 0<Fg) (hf₀ : 0<f₀) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ)
    (hα : 1<α N ∧ α N ≤ 2) (hρ : 0 ≤ ρ N)
    (X : ParameterSpace (Fintype.card {z // z ∈ tbCentres R m}) → VariantDatumRaw)
    (η : ParameterSpace (Fintype.card {z // z ∈ tbCentres R m})) (hη : η ∈ doubledParameterBox a _)
    (hx : ∀ ξ ∈ doubledParameterBox A _,IsFiniteVariantDatum M T α ρ χ (X ξ))
    (hcap : ∀ ξ ∈ doubledParameterBox A _,∀ t ∈ fixedTimeInterval T,∀ z,
      ‖variantDatumProfile (X ξ) N t z‖ ≤ C*w1PhaseWeight z)
    (hgrad : ∀ ξ ∈ doubledParameterBox A _,∀ t ∈ fixedTimeInterval T,∀ x y,
      ‖fderiv ℝ (variantDatumProfile (X ξ) N t) y-fderiv ℝ (variantDatumProfile (X ξ) N t) x‖ ≤ H*‖y-x‖)
    (hscore : ∀ ξ ∈ doubledParameterBox A _,∀ t ∈ fixedTimeInterval T,∀ z,
      ‖velocityScore (variantDatumProfile (X ξ) N) t z‖ ≤ B)
    (hJ : ∀ t ∈ fixedTimeInterval T,W1ParameterLogJets (fun ξ=>variantDatumProfile (X ξ) N t) A D)
    (hfc : ∀ ξ ∈ doubledParameterBox A _,Continuous (fun p : (fixedTimeInterval T)×Phase=>variantDatumProfile (X ξ) N p.1 p.2))
    (hsc : ∀ ξ ∈ doubledParameterBox A _,Continuous (fun p : ℝ×Phase=>velocityScore (variantDatumProfile (X ξ) N) p.1 p.2))
    (hEc : ∀ ξ ∈ doubledParameterBox A _,Continuous (fun p : ℝ×Pos=>variantRieszField (α N) (ρ N) χ (variantDatumProfile (X ξ) N) p.1 p.2))
    (hden : ∀ s ∈ fixedTimeInterval T,∀ x,spatialDensity (variantDatumProfile (X η) N) s x ≤ F)
    (hfield : ∀ s ∈ fixedTimeInterval T,∀ x,‖variantRieszField (α N) (ρ N) χ (variantDatumProfile (X η) N) s x‖ ≤ E)
    (hdec0 : ∀ s ∈ fixedTimeInterval T,∀ z,‖variantDatumProfile (X η) N s z‖ ≤ D₀*japaneseBracket z^(-(8:ℝ)))
    (hdec1 : ∀ s ∈ fixedTimeInterval T,∀ z,‖fderiv ℝ (variantDatumProfile (X η) N s) z‖ ≤ D₁*japaneseBracket z^(-(8:ℝ)))
    (hupper : ∀ q ∈ closedBall (0:Phase) (2*R+5),variantDatumProfile (X η) N 0 q ≤ Fg)
    (hlow : ∀ q ∈ closedBall (0:Phase) (2*R+7),f₀ ≤ variantDatumProfile (X η) N 0 q)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ (variantDatumProfile (X η) N))) Φ)
    (hΦc : Continuous (fun p : ℝ×Phase=>Φ p.1 0 p.2))
    (hpush : ∀ t ∈ fixedTimeInterval T,MeasurePreserving (Φ t 0)
      (vlasovMeasure (variantDatumProfile (X η) N) 0) (vlasovMeasure (variantDatumProfile (X η) N) t))
    (hemb : ∀ t ∈ fixedTimeInterval T,MeasurableEmbedding (Φ t 0))
    (hinit : ∀ i z,fisherScore (fun ξ=>variantDatumProfile (X ξ) N 0) a η z i=
      bumpAt m (tbCen R m i) z-∫ p,bumpAt m (tbCen R m i) p*variantDatumProfile (X η) N 0 p)
    {G : ℝ}
    (hEntry : G ≤ ∑ a ∈ tbCentres R m,∑ b ∈ tbCentres R m,
      (w1_variantEntry (variantDatumProfile (X η) N)
        (J_kernel (w1VariantPulledKernel (α N) (ρ N) χ (variantDatumProfile (X η) N) Φ) t) m a b)^2)
    (hsmall : let Q := B*(F*(4*Real.pi)+2+E)
      Q*Real.exp (Q*T)*t ≤ 1/2)
    (hrem : let Q := B*(F*(4*Real.pi)+2+E)
      let C₀ := (B*(1+E))^2*(F*(72*Real.pi)+2*(F*(4*Real.pi)+1)+1)
      let C4 := Real.sqrt (Real.sqrt (2*C₀^2*(F*(4*Real.pi)+2)))
      (Fg*tbW^2/64)^2 * (((C4*Real.exp (Q*T))^2+2*C4*(C4*Real.exp (Q*T)))*t^2)^2 ≤ G/4) :
    let P : ParameterizedLaw (Fintype.card {z // z ∈ tbCentres R m}) :=
      ⟨fun ξ=>variantDatumProfile (X ξ) N 0,fun n t ξ=>variantDatumProfile (X ξ) n t⟩
    let c := f₀*((1/2:ℝ)^3*tbW)^2*(f₀*tbW^2/4096)/4
    let C := 9*(Fg*tbW^2/64)/4
    matrixSpectralBounds c C (fisherInitial P a η) ∧
    matrixSpectralBounds c C (fisherTime P a N t η) ∧
    G/4 ≤ posteriorFullHSSq P a N t η := by
  intro P c C'
  let f := variantDatumProfile (X η) N
  have hη' := interior_subset (w1_variant_smaller_box_interior haA _ hη)
  have h0 : (0:ℝ) ∈ fixedTimeInterval T := ⟨le_rfl,hT.le⟩
  have hf := (hx η hη').classical N hN
  have hp := (hx η hη').positive N hN
  have hmass := (hx η hη').mass_one N hN
  have hfm (s : ℝ) (hs : s ∈ fixedTimeInterval T) : Measurable (f s) :=
    ((hx η hη').contDiff_time N hN s hs).continuous.measurable
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_oneParticleMeasure_of_density ⟨hp 0 h0,hf.integrable 0 h0,hmass 0 h0⟩
  obtain ⟨Op,hK,hS,hrow,hcol,hGb⟩ := w1_variant_actual_generator hχ hα hρ hf hp hfm hpush hΦc (hsc η hη') (hEc η hη')
    hF hE hB hden hfield (hscore η hη')
  have hQ : 0 ≤ B*(F*(4*Real.pi)+2+E) := by positivity
  have hcent (s : ℝ) (hs : s ∈ fixedTimeInterval T) : IsSeparatelyCentredKernel (vlasovMeasure f 0) (Op.K s) := by
    rw [hK]
    exact w1_variant_pulled_centred (hpush s hs) (hemb s hs)
      (w1_variant_kernel_centred hχ hα hρ hf hs (hp s hs)
        (((hx η hη').contDiff_time N hN s hs).of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast hM)))
        (hmass s hs) hD₀ hD₁ (hdec0 s hs) (hdec1 s hs)
        ((hEc η hη').comp (continuous_const.prodMk continuous_id)).measurable (hfield s hs))
  have hKm : Measurable (fun p : ℝ×(Phase×Phase)=>Op.K p.1 p.2.1 p.2.2) := by
    rw [hK]
    exact w1_variant_pulled_joint hχ hα.1 hρ hΦc (hsc η hη') (hEc η hη')
  have hU := (w1_variant_propagator_small Op hQ hGb ht).trans hsmall
  have hJK := w1_variant_J_grid_entry Op ht hQ hcent hS hrow hcol hKm m
  obtain ⟨hRem,hRemB⟩ := w1_variant_actual_remainder hχ hα hρ hT.le hf hp hfm hpush hemb Op hK hF hE hB hQ
    (fun s hs x=>by
      have hpos : 0≤spatialDensity (variantDatumProfile (X η) N) s x := integral_nonneg fun v=>(hp s hs (x,v)).le
      rw [abs_of_nonneg hpos]
      exact hden s hs x)
    hfield (hscore η hη') hS hGb t ht
  have hrem' : (Fg*tbW^2/64)^2*hsNormSq (w1VariantAdjointRemainder Op t) hRem ≤ G/4 := by
    rw [←hsNorm_sq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsNorm_nonneg _ _) hRemB 2) (sq_nonneg _)).trans hrem
  obtain ⟨h0gram,hTgram⟩ := w1_variant_actual_fisher_frame hM hN hT.le ht ha haA hD hH hC hB hχ hα hρ X η hη hx hcap hgrad hscore hJ hfc hsc hEc hΦ hΦc hpush hemb Op hK hKm hinit
  refine w1_variant_pure_certificate Op ht hcent hS R Fg f₀ hR hFg hf₀ hm hupper hlow hU hJK hRem hrem' ?_ P a N η h0gram hTgram
  rw [hK]
  exact hEntry

end RieszChaos.ProofsB
