module

public import RieszChaos.ProofsB.InfoGram.AverageUniform
public import RieszChaos.ProofsB.InfoGram.BlockAveraging

/-! # Posterior information bound on the single infinite parameter law -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal Topology

/-- The exact active-block hypotheses left by the analytic regularity
argument. The measured time matrix is compared with the unmixed
transported score Gram, not with an arbitrary diagonal bound. -/
structure InfoGramBlockCertificate
    {ell : ℕ → ℕ} (j m M N : ℕ) (a T t c C cI CM L Cstar : ℝ)
    (choice : FixedQChoice)
    (x : (∀ k, ParameterSpace (ell k)) → FixedDatumRaw)
    (μ : Measure ((k : {k : ℕ // k ≠ j}) → ParameterSpace (ell k.1))) where
  D : ((k : {k : ℕ // k ≠ j}) → ParameterSpace (ell k.1)) → ParameterizedLaw (ell j)
  S : ((k : {k : ℕ // k ≠ j}) → ParameterSpace (ell k.1)) → ℝ → Config N → Config N
  H : ((k : {k : ℕ // k ≠ j}) → ParameterSpace (ell k.1)) →
    ParameterSpace (ell j) → Matrix (Fin (ell j)) (Fin (ell j)) ℝ
  identify : ∀ᵐ ω ∂μ, ∀ᵐ η ∂uniformParameterMeasure a (ell j),
    let X := x (infoGram_patch_block j (ω,η))
    IsFiniteFixedDatum M T X ∧ fixedDatumFlows X N = S ω ∧
    (D ω).f0 η = fixedDatumProfile X 0 ∧
    (D ω).qt N t η = fixedQ choice (fixedDatumProfile X) N t
  analytic : ∀ᵐ ω ∂μ, PosteriorDerivativeBounds (D ω) a N t m Cstar ∧
    PosteriorDensityAssumptions (D ω) a N t ∧ IsRieszParticleFlow 2 (S ω) ∧
    (∀ η ∈ doubledParameterBox a (ell j),
      matrixSpectralBounds c C (fisherInitial (D ω) a η) ∧ matrixSpectralBounds c C (H ω η)) ∧
    (∀ η ∈ doubledParameterBox a (ell j), ∀ i k,
      |fisherTime (D ω) a N t η i k-H ω η i k| ≤ CM*(m:ℝ)^18/N) ∧
    (∀ η ∈ doubledParameterBox a (ell j),
      cI*L^2*t*Real.log m ≤ matrixHSSq (H ω η-fisherInitial (D ω) a η))

/-- The constants are chosen before revealing any inactive block. In
particular the error ρ(N) is uniform in those blocks, in N's active
coordinate, and in the choice of reference. -/
theorem infoGram_posterior_product
    (c C cI K : ℝ) (hc : 0<c) (hC : 0<C) (hcI : 0<cI) (hK : 0≤K) :
    ∃ b : ℝ, 0<b ∧ ∀ (CM L Cstar : ℝ), 0≤CM → 0<L → 0<Cstar →
      ∃ (ρ : ℕ → ℝ) (N₀ : ℕ), (∀ N, 0≤ρ N) ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ (ell : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0<a j)
        (j m M N : ℕ) {T t : ℝ} (ht : t ∈ fixedTimeInterval T) (choice : FixedQChoice)
        (x : (∀ k, ParameterSpace (ell k)) → FixedDatumRaw),
        N₀ ≤ N → 2 ≤ m → (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) →
        (ell j:ℝ) ≤ K*(m:ℝ)^6 → (ell j:ℝ) ≤ (C+c/2)*(m:ℝ)^6 →
        (N:ℝ)^(-(1:ℝ)/100) ≤ a j → ((Real.log m)^2)⁻¹ ≤ t →
        Measurable (fun p => fixedAffinity N choice (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t) →
        InfoGramBlockCertificate j m M N (a j) T t c C cI CM L Cstar choice x
          (Measure.infinitePi fun k : {k : ℕ // k ≠ j} => uniformParameterMeasure (a k.1) (ell k.1)) →
        (∫⁻ p, ENNReal.ofReal (fixedAffinity N choice (fixedDatumFlows (x p) N)
          (fixedDatumProfile (x p)) t)
          ∂(Measure.infinitePi fun k => uniformParameterMeasure (a k) (ell k))) ≤
          ENNReal.ofReal ((1+ρ N)*(m:ℝ)^(-(b*L^2*t))) := by
  obtain ⟨b,hb,h⟩ := infoGram_average_uniform_frequency c C cI K hc hC hcI hK
  refine ⟨b,hb,?_⟩
  intro CM L Cstar hCM hL hCs
  obtain ⟨ρ,n,hρ,hlim,hBound⟩ := h CM L Cstar hCM hL hCs
  refine ⟨ρ,n,hρ,hlim,?_⟩
  intro ell a ha j m M N T t ht choice x hn hm hmN hd hd' hwidth htime hMeas certificate
  refine infoGram_block_affinity_under_product ell a ha j M N ht choice x
    certificate.D certificate.S _ hMeas certificate.identify ?_
  filter_upwards [certificate.analytic] with ω hω
  obtain ⟨hDer,hDensity,hFlow,hSpec,hDiff,hGap⟩ := hω
  exact ⟨hDensity,hFlow,hBound N m (ell j) (a j) t (certificate.D ω) (certificate.S ω)
    hn hm hmN hd hd' hwidth htime hDer hDensity hFlow (certificate.H ω) hSpec hDiff hGap⟩

end RieszChaos
