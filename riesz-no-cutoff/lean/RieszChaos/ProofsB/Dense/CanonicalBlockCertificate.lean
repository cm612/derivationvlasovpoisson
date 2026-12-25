module

public import RieszChaos.ProofsB.Dense.CanonicalBlockDensity
public import RieszChaos.ProofsB.Dense.CanonicalDatum
public import RieszChaos.ProofsB.Dense.PositiveProductRate
public import RieszChaos.ProofsB.Dense.CanonicalMixtureBudget

/-! # Assemble a true dense posterior block from its precise analytic inputs -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter

/-- The canonical Newton flow, the two positive probability densities
and the exact identification clauses are not analytic assumptions.
Only the derivative/Fisher estimates and their measurable
representations are inputs for the same active block. -/
theorem dense_canonical_block_certificate {ell : ℕ→ℕ} (j m M N k : ℕ)
    (hN : 2 ≤ N) (hk : k ≤ N) {a T t c C Cstar G : ℝ}
    (ht : t∈fixedTimeInterval T) (hc : 0 < c) (hG : 0 ≤ G)
    (X : (∀ l,ParameterSpace (ell l))→FixedDatumRaw)
    (μ : Measure ((l : {l : ℕ // l≠j})→ParameterSpace (ell l.1)))
    (hData : ∀ᵐ ω ∂μ,∀ η∈doubledParameterBox a (ell j),
      IsSmoothFixedDatum T (X (infoGram_patch_block j (ω,η))))
    (hSupport : ∀ᵐ η ∂uniformParameterMeasure a (ell j),η∈doubledParameterBox a (ell j))
    (hPure : ∀ᵐ ω ∂μ,
      let P := denseCanonicalBlockLaw j .pure (denseCanonicalDatum ∘ X) ω
      FisherSpectralBounds P a N t c C ∧
        ∀ η∈doubledParameterBox a (ell j),G ≤ posteriorPositivePartHSSq P a N k t η)
    (hMix : ∀ᵐ ω ∂μ,
      let P := denseCanonicalBlockLaw j .pure (denseCanonicalDatum ∘ X) ω
      let Q := denseCanonicalBlockLaw j .mixture (denseCanonicalDatum ∘ X) ω
      ∀ η∈doubledParameterBox a (ell j),
        matrixHSSq (fisherTime Q a N t η-fisherTime P a N t η) ≤ min ((c/2)^2) (G/4))
    (choice : FixedQChoice)
    (hRegs : ∀ᵐ ω ∂μ,
      let D := denseCanonicalBlockLaw j choice (denseCanonicalDatum ∘ X) ω
      PosteriorDerivativeBounds D a N t m Cstar ∧
      JointMeasurableOnDoubledBox D.f0 a ∧ JointMeasurableOnDoubledBox (D.qt N t) a ∧
      fisherEntryIntegrable D.f0 a ∧ fisherEntryIntegrable (D.qt N t) a) :
    Nonempty (DensePositiveBlockCertificate j m M N k a T t (c/2) (C+c/2) Cstar (G/4) choice
      (denseCanonicalDatum ∘ X) μ) := by
  let D := denseCanonicalBlockLaw j choice (denseCanonicalDatum ∘ X)
  refine ⟨⟨D,fun _=>denseCanonicalNewton N,?_,?_⟩⟩
  · filter_upwards [hData] with ω hω
    filter_upwards [hSupport] with η hη
    exact ⟨(dense_canonical_datum_smooth (hω η hη)).toFinite M,rfl,rfl,rfl⟩
  · filter_upwards [hData,hPure,hMix,hRegs] with ω hω hp hm hreg
    obtain ⟨hDer,hM₀,hMt,hI₀,hIt⟩ := hreg
    obtain ⟨hD₀,hDt⟩ := dense_canonical_block_positive_density j N hN choice
      (denseCanonicalDatum ∘ X) ω ht (fun η hη=>dense_canonical_datum_smooth (hω η hη))
    refine ⟨hDer,⟨hD₀,hDt,hM₀,hMt,hI₀,hIt⟩,dense_canonical_newton_isFlow N,?_⟩
    let P := denseCanonicalBlockLaw j .pure (denseCanonicalDatum ∘ X) ω
    cases choice with
    | pure =>
      refine dense_canonical_mixture_budget hk (by omega) P P a t c C G hc hG rfl hp.1 hp.2 ?_
      intro η _
      simp [matrixHSSq,sq_nonneg,div_nonneg hG (by norm_num : (0:ℝ) ≤ 4)]
    | mixture =>
      let Q := denseCanonicalBlockLaw j .mixture (denseCanonicalDatum ∘ X) ω
      exact dense_canonical_mixture_budget hk (by omega) P Q a t c C G hc hG rfl hp.1 hp.2 hm

end RieszChaos.ProofsB
