module

public import RieszChaos.ProofsB.InfoGram.LogParameterSlopeWithin
public import RieszChaos.ProofsB.InfoGram.ShortCenteredParameterRow
public import RieszChaos.ProofsB.Dense.LogCharacteristicIntegral

/-! # The actual pulled-back parameter score satisfies the pointwise linear equation -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology

/-- The score equation at a point of the reference characteristic.
The parameter derivatives are of the actual smooth family and the
force derivative is of the uncut kernel. The only local domination
needed in time is for the single reference difference quotient. -/
theorem infoGram_short_pointwise_score_eq_within {T t a : ℝ} (ht : t∈fixedTimeInterval T)
    (X : ℝ→FixedDatumRaw) (g' : ℝ→Phase→ℝ)
    {U : Set ℝ} (ha : a∈U) (hu : UniqueDiffWithinAt ℝ U a) (hx : ∀ η∈U,IsFiniteFixedDatum 1 T (X η))
    {Φ : ℝ→ℝ→Phase→Phase}
    (H : SoftVlasovFrameFields T (fixedDatumProfile (X a)) Φ)
    (hf : SoftProfileCoulomb T (fixedDatumProfile (X a))) (hT : 0≤T) (z : Phase)
    (hD₀ : HasDerivWithinAt (fun η=>fixedDatumProfile (X η) 0 z) (g' 0 z) U a)
    (hDt : HasDerivWithinAt (fun η=>fixedDatumProfile (X η) t (Φ t 0 z)) (g' t (Φ t 0 z)) U a)
    (hMass : ∀ s∈Ioc 0 t,Integrable (g' s) ∧ (∫ p,g' s p)=0)
    (hForceInt : ∀ s∈Ioc 0 t,Integrable
      (fun p : Phase=>g' s p • rieszKernel 2 ((Φ s 0 z).1-p.1))) :
    let g := fun η=>fixedDatumProfile (X η)
    let f := g a
    let Ψ (η s : ℝ) := velocityScore (g η) s (Φ s 0 z)
    let E (η s : ℝ) := rieszField 2 f s (Φ s 0 z).1 - rieszField 2 (g η) s (Φ s 0 z).1
    (∀ s∈Ioc 0 t,ContinuousWithinAt (fun η=>Ψ η s) U a) →
    (∀ s∈Ioc 0 t,HasDerivWithinAt (fun η=>rieszField 2 (g η) s (Φ s 0 z).1)
      (∫ p : Phase,g' s p • rieszKernel 2 ((Φ s 0 z).1-p.1)) U a) →
    (∀ η∈U,IntervalIntegrable (fun s=>inner ℝ (Ψ η s) (E η s)) volume 0 t) →
    (∃ A : ℝ→ℝ,IntegrableOn A (Ioc 0 t) ∧ ∀ η∈U,∀ s∈Ioc 0 t,
      |inner ℝ (Ψ η s) ((η-a)⁻¹ • E η s)| ≤ A s) →
    g' t (Φ t 0 z) / f t (Φ t 0 z) =
      g' 0 z / f 0 z - ∫ s in (0:ℝ)..t,∫ p,
        pulledBackKernel 2 f Φ s z p * (g' s (Φ s 0 p)/f s (Φ s 0 p)) ∂(vlasovMeasure f 0) := by
  intro g f Ψ E hΨ hE hI hbound
  let E' (s : ℝ) := -(∫ p : Phase,g' s p • rieszKernel 2 ((Φ s 0 z).1-p.1))
  let L₀ (η : ℝ) := Real.log (g η 0 z)
  let L (η : ℝ) := Real.log (g η t (Φ t 0 z))
  have hL₀ : HasDerivWithinAt L₀ (g' 0 z / f 0 z) U a :=
    hD₀.log ((hx a ha).positive 0 ⟨le_rfl,hT⟩ z).ne'
  have hLt : HasDerivWithinAt L (g' t (Φ t 0 z)/f t (Φ t 0 z)) U a :=
    hDt.log ((hx a ha).positive t ht (Φ t 0 z)).ne'
  have hFrame : DenseShortFrame 2 T f Φ :=
    ⟨H.identity,H.composition,fun s hs t ht z=>H.deriv s hs t ht z⟩
  have hdE (s : ℝ) (hs : s∈Ioc 0 t) : HasDerivWithinAt (fun η=>E η s) (E' s) U a :=
    (hE s hs).const_sub _
  obtain ⟨A,hA,hA'⟩ := hbound
  have heq := infoGram_log_parameter_slope_within ht.1 L₀ L _ ha hL₀ Ψ E E'
    (fun s _=>sub_self _) hΨ hdE
    (fun η hη=>(hI η hη).1) A hA hA'
    (fun η hη=>dense_log_characteristic_integral (hx η hη) hFrame ht z (hI η hη))
  rw [← hLt.derivWithin hu,heq.derivWithin hu,sub_eq_add_neg]
  congr 1
  rw [← intervalIntegral.integral_neg,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s∈softTimeInterval T := ⟨hs.1.le,hs.2.trans ht.2⟩
  rw [infoGram_short_centered_parameter_row hf H hT hs' (g' s) z
    (hMass s hs).1 (hMass s hs).2 (hForceInt s hs)]
  simp only [Ψ,E',g,inner_neg_right]

end RieszChaos.ProofsB
