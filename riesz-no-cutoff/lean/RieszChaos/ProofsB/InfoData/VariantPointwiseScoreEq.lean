module
public import RieszChaos.ProofsB.InfoData.VariantCenteredParameterRow
public import RieszChaos.ProofsB.InfoData.VariantLogCharacteristic
public import RieszChaos.ProofsB.InfoData.VariantLogParameterSlope

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology

theorem w1_variant_pointwise_score_eq {M N : ℕ} (hM : 1≤M) (hN : 2≤N)
    {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {T t a : ℝ} (ht : t∈fixedTimeInterval T)
    (X : ℝ→VariantDatumRaw) (g' : ℝ→Phase→ℝ)
    {U : Set ℝ} (hU : U∈𝓝 a) (hx : ∀ η∈U,IsFiniteVariantDatum M T α ρ χ (X η))
    {Φ : ℝ→ℝ→Phase→Phase}
    (H : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ (variantDatumProfile (X a) N))) Φ)
    (hpush : ∀ s∈fixedTimeInterval T,MeasurePreserving (Φ s 0)
      (vlasovMeasure (variantDatumProfile (X a) N) 0) (vlasovMeasure (variantDatumProfile (X a) N) s))
    (hemb : ∀ s∈fixedTimeInterval T,MeasurableEmbedding (Φ s 0))
    (hfm : ∀ s∈fixedTimeInterval T,Measurable (variantDatumProfile (X a) N s)) (hT : 0≤T) (z : Phase)
    (hD₀ : HasDerivAt (fun η=>variantDatumProfile (X η) N 0 z) (g' 0 z) a)
    (hDt : HasDerivAt (fun η=>variantDatumProfile (X η) N t (Φ t 0 z)) (g' t (Φ t 0 z)) a)
    (hMass : ∀ s∈Ioc 0 t,Integrable (g' s) ∧ (∫ p,g' s p)=0)
    (hForceInt : ∀ s∈Ioc 0 t,Integrable
      (fun p : Phase=>g' s p • variantKernel (α N) (ρ N) χ ((Φ s 0 z).1-p.1))) :
    let g := fun η=>variantDatumProfile (X η) N
    let f := g a
    let Ψ (η s : ℝ) := velocityScore (g η) s (Φ s 0 z)
    let E (η s : ℝ) := variantRieszField (α N) (ρ N) χ f s (Φ s 0 z).1 - variantRieszField (α N) (ρ N) χ (g η) s (Φ s 0 z).1
    (∀ s∈Ioc 0 t,ContinuousAt (fun η=>Ψ η s) a) →
    (∀ s∈Ioc 0 t,HasDerivAt (fun η=>variantRieszField (α N) (ρ N) χ (g η) s (Φ s 0 z).1)
      (∫ p : Phase,g' s p • variantKernel (α N) (ρ N) χ ((Φ s 0 z).1-p.1)) a) →
    (∀ η∈U,IntervalIntegrable (fun s=>inner ℝ (Ψ η s) (E η s)) volume 0 t) →
    (∃ A : ℝ→ℝ,IntegrableOn A (Ioc 0 t) ∧ ∀ η∈U,∀ s∈Ioc 0 t,
      |inner ℝ (Ψ η s) ((η-a)⁻¹ • E η s)| ≤ A s) →
    g' t (Φ t 0 z) / f t (Φ t 0 z) =
      g' 0 z / f 0 z - ∫ s in (0:ℝ)..t,∫ p,
        w1VariantPulledKernel (α N) (ρ N) χ f Φ s z p * (g' s (Φ s 0 p)/f s (Φ s 0 p)) ∂(vlasovMeasure f 0) := by
  intro g f Ψ E hΨ hE hI hbound
  let E' (s : ℝ) := -(∫ p : Phase,g' s p • variantKernel (α N) (ρ N) χ ((Φ s 0 z).1-p.1))
  let L₀ (η : ℝ) := Real.log (g η 0 z)
  let L (η : ℝ) := Real.log (g η t (Φ t 0 z))
  have ha := mem_of_mem_nhds hU
  have hL₀ : HasDerivAt L₀ (g' 0 z / f 0 z) a :=
    hD₀.log ((hx a ha).positive N hN 0 ⟨le_rfl,hT⟩ z).ne'
  have hLt : HasDerivAt L (g' t (Φ t 0 z)/f t (Φ t 0 z)) a :=
    hDt.log ((hx a ha).positive N hN t ht (Φ t 0 z)).ne'
  have hdE (s : ℝ) (hs : s∈Ioc 0 t) : HasDerivAt (fun η=>E η s) (E' s) a :=
    (hE s hs).const_sub _
  obtain ⟨A,hA,hA'⟩ := hbound
  have heq := w1_variant_log_parameter_slope ht.1 L₀ L _ hL₀ Ψ E E'
    (fun s _=>sub_self _) hΨ hdE hU
    (fun η hη=>(hI η hη).1) A hA hA'
    (fun η hη=>w1_variant_log_characteristic_integral (hx η hη) hM hN H ht z (hI η hη))
  rw [hLt.unique heq,sub_eq_add_neg]
  congr 1
  rw [← intervalIntegral.integral_neg,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s∈fixedTimeInterval T := ⟨hs.1.le,hs.2.trans ht.2⟩
  rw [w1_variant_centered_parameter_row (hpush s hs') (hemb s hs') ((hx a ha).positive N hN s hs') (hfm s hs') (g' s) z
    (hMass s hs).1 (hMass s hs).2 (hForceInt s hs)]
  simp only [Ψ,E',g,inner_neg_right]


end RieszChaos.ProofsB
