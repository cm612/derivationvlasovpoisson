module

public import RieszChaos.ProofsB.SoftReverse.Sdv4Path
public import RieszChaos.ProofsB.SoftReverse.Sdv3Rev

/-! # The logarithm of the density through the reversed expansion (prefix `sdv4_`, H3)

* `sdv4_m_conj`: the scalar `m` is invariant under conjugation by a linear isometry equivalence.
* `sdv4_R S0 S Z`: the right-hand side of `sde3_expansion'` for the reversed data at `F Z`, time `t₀`.
* `sdv4_log` (H3): `log (sdvaRho S g t₀ Z) = -m r.𝒞 - pairKernelAverage r.H Z - sdv4_R S0 S Z`
  for `r = sdv3_term S0`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

universe u

/-- Conjugating back by the inverse isometry recovers the operator. -/
lemma sdv4_conj_inv {K H : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : K ≃ₗᵢ[ℝ] H) (A : K →L[ℝ] K) :
    sdv3_conjE E.symm (sdv3_conjE E A) = A := by
  ext x
  simp [sdv3_conjE_apply]

/-- **The scalar `m` is invariant under conjugation by a linear isometry equivalence.** -/
theorem sdv4_m_conj {K H : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : K ≃ₗᵢ[ℝ] H) (A : K →L[ℝ] K) :
    RieszChaos.m (sdv3_conjE E A) = RieszChaos.m A := by
  classical
  by_cases hA : Nonempty (HasSpectralResolution A)
  · obtain ⟨res⟩ := hA
    rw [m_eq_spectralLogMass res, m_eq_spectralLogMass (sdv3_conjE_res E res)]
    rfl
  · have hB : ¬ Nonempty (HasSpectralResolution (sdv3_conjE E A)) := by
      rintro ⟨r⟩
      apply hA
      refine ⟨?_⟩
      have h := sdv3_conjE_res E.symm r
      rwa [sdv4_conj_inv] at h
    simp only [RieszChaos.m, dif_neg hA, dif_neg hB]

/-- The right-hand side of `sde3_expansion'` for the reversed data `(sdyRevG t₀ g, sdyRevΦ t₀ Φ)`,
with the reversed flow `sdv4_Sr S`, at the configuration `sdv4_F Z` and time `t₀`. -/
noncomputable def sdv4_R {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {N : ℕ} (S0 : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ)
    (S : ℝ → Config N → Config N) (Z : Config N) : ℝ :=
  -(∫ s in (0 : ℝ)..t₀, sdeErr χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)
      (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)) s (S0.Ot.P s t₀)
      (sdeξ (sdyRevΦ t₀ Φ) (sdv4_Sr S) s (sdv4_F Z)))
    + ∫ s in (0 : ℝ)..t₀, (N : ℝ)⁻¹ * ∑ i : Fin N,
      ⟪velocityScore (sdyRevG t₀ g) s (sdv4_Sr S s (sdv4_F Z) i),
        regularisedRieszField 2 χ d (sdyRevG t₀ g) s (position (sdv4_Sr S s (sdv4_F Z) i))⟫_ℝ

/-- The pair statistic of the flipped kernel is the pair statistic of the reversed kernel. -/
lemma sdv4_pKA_flip {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {N : ℕ} (S0 : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ)
    (Z : Config N) :
    pairKernelAverage (fun z w => -S0.Ot.P 0 t₀ z w) (sdv4_F Z) = pairKernelAverage (sdv3_H S0.Ot) Z :=
  rfl

/-- **H3.**  The logarithm of the density `sdvaRho S g t₀` at `Z` is given by the reversed
second-order expansion, with the scalar and the pair statistic of the term `sdv3_term S0`. -/
theorem sdv4_log {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {N : ℕ} (S0 : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ)
    {S : ℝ → Config N → Config N} (hS : IsRegularisedParticleFlow χ d S) (hN : 2 ≤ N)
    (Z : Config N) :
    Real.log (sdvaRho S g t₀ Z)
      = -RieszChaos.m (sdv3_term S0).𝒞 - pairKernelAverage (sdv3_term S0).H Z - sdv4_R S0 S Z := by
  have ht₀ : t₀ ∈ softTimeInterval t₀ := ⟨S0.h0.le, le_rfl⟩
  have hD' := sdy_reverse S0.hD S0.h0 S0.ht
  have hexp := sde3_expansion' hD' (sdv4_flow hS) hN S0.Ot (sdv4_F Z) ht₀
  have hP := sdv4_path hS g t₀ Z
  have hm := sdv4_m_conj (sdv3_E S0) (A_t_R S0.Ot.U t₀)
  have h𝒞 : (sdv3_term S0).𝒞 = sdv3_conjE (sdv3_E S0) (A_t_R S0.Ot.U t₀) := rfl
  have hH : (sdv3_term S0).H = sdv3_H S0.Ot := rfl
  rw [sdv4_log_rho, h𝒞, hH, hm]
  unfold sdv4_R
  have hpk := sdv4_pKA_flip S0 Z
  linarith
end RieszChaos.ProofsB
