module

public import RieszChaos.Information.Posterior

/-! # Averaged affinity from a uniform information gap -/

@[expose] public section
namespace RieszChaos
open Set Filter
open scoped ENNReal Topology

/-- The full-posterior estimate turns a lower bound on every information
gap in the doubled box into the corresponding averaged affinity estimate.
Setting `I = b * L^2 * t * log m` is the specialization in eq:average. -/
theorem infoGram_average_of_gap (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ b : ℝ, 0 < b ∧ ∀ Cstar : ℝ, 0 < Cstar → ∃ ρ : ℕ → ℝ,
      (∀ N, 0 ≤ ρ N) ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ (N m ell : ℕ) (a t I : ℝ) (D : ParameterizedLaw ell) (S : ℝ → Config N → Config N),
        0 < N → 2 ≤ m → (m : ℝ) ≤ (N : ℝ)^((1 : ℝ)/10000) → (ell : ℝ) ≤ C*(m : ℝ)^6 →
        (N : ℝ)^(-(1 : ℝ)/100) ≤ a → 0 < t →
        FisherSpectralBounds D a N t c C → PosteriorDerivativeBounds D a N t m Cstar →
        PosteriorDensityAssumptions D a N t → IsRieszParticleFlow 2 S →
        (∀ η ∈ doubledParameterBox a ell, I ≤ posteriorFullHSSq D a N t η) →
        posteriorAveragedAffinity (le_refl N) S D a t ≤
          ENNReal.ofReal ((1+ρ N)*Real.exp (-b*I)) := by
  obtain ⟨b,hb,hpost⟩ := lemma_posterior c C hc hC
  refine ⟨b,hb,fun Cstar hCstar => ?_⟩
  obtain ⟨ρ,hρ,hρlim,hρpost⟩ := hpost Cstar hCstar
  refine ⟨ρ,hρ,hρlim,?_⟩
  intro N m ell a t I D S hN hm hmN hell ha ht hs hd hdata hS hI
  have hN₀ : (0:ℝ) < N := by exact_mod_cast hN
  have ha₀ : 0 ≤ a := (Real.rpow_nonneg hN₀.le _).trans ha
  have hP : (1/2 : ℝ) ≤ posteriorP N N := by
    unfold posteriorP
    rw [div_self hN₀.ne']
    norm_num
  have hgap : I ≤ posteriorFullInfExponent D a N t := by
    unfold posteriorFullInfExponent infOverDoubledBox
    apply le_csInf ((show (doubledParameterBox a ell).Nonempty from ⟨0,zero_mem_doubledParameterBox ha₀⟩).image _)
    rintro _ ⟨η,hη,rfl⟩
    exact hI η hη
  refine ((hρpost N m ell N a t D S le_rfl hm hmN hell ha ht hP hs hd hdata hS).2 rfl).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hgap (neg_nonpos.mpr hb.le)))
    (by linarith [hρ N]))

end RieszChaos
