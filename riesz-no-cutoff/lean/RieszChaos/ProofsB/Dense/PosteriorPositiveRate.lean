module

public import RieszChaos.ProofsB.Dense.MarginalProduct
public import RieszChaos.Information.Posterior

/-! # Marginal posterior rates from the positive-part information alone -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- For a true marginal the needed exponent is the squared positive
part, uniformly on the doubled box. The posterior constant and remainder
are independent of the frozen inactive coordinates. -/
theorem dense_marginal_posterior_positive_rate
    (c C : ℝ) (hc : 0<c) (hC : 0<C) :
    ∃ b : ℝ, 0<b ∧ ∀ Cstar : ℝ, 0<Cstar →
      ∃ ρ : ℕ→ℝ, (∀ N, 0≤ρ N) ∧ Tendsto ρ atTop (𝓝 0) ∧
        ∀ (N m ell k : ℕ) (hk : k≤N) (a t G : ℝ)
          (D : ParameterizedLaw ell) (S : ℝ → Config N → Config N),
          (0 < a) → (2 ≤ m) → ((m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000)) →
          ((ell:ℝ) ≤ C*(m:ℝ)^6) → ((N:ℝ)^(-(1:ℝ)/100) ≤ a) →
          (0 < t) → ((1/2:ℝ) ≤ posteriorP N k) →
          FisherSpectralBounds D a N t c C →
          PosteriorDerivativeBounds D a N t m Cstar →
          PosteriorDensityAssumptions D a N t → IsRieszParticleFlow 2 S →
          (∀ η ∈ doubledParameterBox a ell, G≤posteriorPositivePartHSSq D a N k t η) →
          posteriorAveragedAffinity hk S D a t ≤ ENNReal.ofReal ((1+ρ N)*Real.exp (-(b*G))) := by
  obtain ⟨b,hb,H⟩ := lemma_posterior c C hc hC
  refine ⟨b,hb,?_⟩
  intro Cstar hCs
  obtain ⟨ρ,hρ,hLim,hPost⟩ := H Cstar hCs
  refine ⟨ρ,hρ,hLim,?_⟩
  intro N m ell k hk a t G D S ha hm hmN hdim hw ht hp hS hD hP hFlow hGap
  have hInf : G≤posteriorInfExponent D a N k t := by
    unfold posteriorInfExponent infOverDoubledBox
    apply le_csInf ((show (doubledParameterBox a ell).Nonempty from
      ⟨0,zero_mem_doubledParameterBox ha.le⟩).image _)
    rintro _ ⟨η,hη,rfl⟩
    exact hGap η hη
  refine (hPost N m ell k a t D S hk hm hmN hdim hw ht hp hS hD hP hFlow).1.trans
    (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (by linarith [hρ N])
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hInf hb.le])

end RieszChaos
