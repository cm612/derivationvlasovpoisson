module

public import RieszChaos.ProofsB.Dense.PosteriorPositiveRate

/-! # Exact marginal posterior estimate under one infinite parameter law -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Everything required on an active block, in terms of the actual Fisher
matrices and actual densities. No affinity bound is part of the input. -/
structure DensePositiveBlockCertificate
    {ell : ℕ→ℕ} (j m M N k : ℕ) (a T t c C Cstar G : ℝ)
    (choice : FixedQChoice) (x : (∀ l, ParameterSpace (ell l)) → FixedDatumRaw)
    (μ : Measure ((l : {l : ℕ // l≠j}) → ParameterSpace (ell l.1))) where
  D : ((l : {l : ℕ // l≠j}) → ParameterSpace (ell l.1)) → ParameterizedLaw (ell j)
  S : ((l : {l : ℕ // l≠j}) → ParameterSpace (ell l.1)) → ℝ → Config N → Config N
  identify : ∀ᵐ ω ∂μ, ∀ᵐ η ∂uniformParameterMeasure a (ell j),
    let X := x (infoGram_patch_block j (ω,η))
    IsFiniteFixedDatum M T X ∧ fixedDatumFlows X N = S ω ∧
    (D ω).f0 η = fixedDatumProfile X 0 ∧
    (D ω).qt N t η = fixedQ choice (fixedDatumProfile X) N t
  analytic : ∀ᵐ ω ∂μ, PosteriorDerivativeBounds (D ω) a N t m Cstar ∧
    PosteriorDensityAssumptions (D ω) a N t ∧ IsRieszParticleFlow 2 (S ω) ∧
    FisherSpectralBounds (D ω) a N t c C ∧
    (∀ η ∈ doubledParameterBox a (ell j), G≤posteriorPositivePartHSSq (D ω) a N k t η)

theorem dense_positive_rate_under_product (c C : ℝ) (hc : 0<c) (hC : 0<C) :
    ∃ b : ℝ, 0<b ∧ ∀ Cstar : ℝ, 0<Cstar →
      ∃ ρ : ℕ→ℝ, (∀ N, 0≤ρ N) ∧ Tendsto ρ atTop (𝓝 0) ∧
        ∀ (ell : ℕ→ℕ) (a : ℕ→ℝ) (ha : ∀ l, 0<a l)
          (j m M N k : ℕ) (hk : k ≤ N) {T t G : ℝ}
          (ht : t∈fixedTimeInterval T) (choice : FixedQChoice)
          (x : (∀ l, ParameterSpace (ell l)) → FixedDatumRaw),
          (2 ≤ m) → ((m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000)) →
          ((ell j:ℝ) ≤ C*(m:ℝ)^6) → ((N:ℝ)^(-(1:ℝ)/100) ≤ a j) →
          (0<t) → ((1/2:ℝ)≤posteriorP N k) →
          Measurable (fun p => denseActualMarginalAffinity choice N k
            (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t) →
          DensePositiveBlockCertificate j m M N k (a j) T t c C Cstar G choice x
            (Measure.infinitePi fun l : {l : ℕ // l≠j} => uniformParameterMeasure (a l.1) (ell l.1)) →
          (∫⁻ p, ENNReal.ofReal (denseActualMarginalAffinity choice N k
            (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t)
            ∂(Measure.infinitePi fun l=>uniformParameterMeasure (a l) (ell l))) ≤
              ENNReal.ofReal ((1+ρ N)*Real.exp (-(b*G))) := by
  obtain ⟨b,hb,H⟩ := dense_marginal_posterior_positive_rate c C hc hC
  refine ⟨b,hb,?_⟩
  intro Cstar hCs
  obtain ⟨ρ,hρ,hρLim,hPost⟩ := H Cstar hCs
  refine ⟨ρ,hρ,hρLim,?_⟩
  intro ell a ha j m M N k hk T t G ht choice x hm hmN hd hw ht0 hp hMeas cert
  refine dense_marginal_block_affinity_under_product ell a ha j M N k hk ht choice x
    cert.D cert.S _ hMeas cert.identify ?_
  filter_upwards [cert.analytic] with ω hω
  obtain ⟨hD,hP,hS,hF,hG⟩ := hω
  exact ⟨hP,hS,hPost N m (ell j) k hk (a j) t G (cert.D ω) (cert.S ω)
    (ha j) hm hmN hd hw ht0 hp hF hD hP hS hG⟩

end RieszChaos
