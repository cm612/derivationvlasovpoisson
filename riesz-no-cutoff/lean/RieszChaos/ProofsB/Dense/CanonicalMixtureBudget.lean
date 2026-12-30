module

public import RieszChaos.ProofsB.Dense.ShortPositiveMixture
public import RieszChaos.ProofsB.Dense.FisherCompression
public import RieszChaos.ProofsB.InfoGram.SpectralMixture
public import RieszChaos.Proofs.PosteriorMomentTests

/-! # The actual optional reference preserves positive gain and common spectrum -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Matrix

/-- One time-Fisher HS bound suffices simultaneously for the common
spectrum and the positive matrix needed by the posterior lemma.
The observed fraction does not amplify the mixture error. -/
theorem dense_canonical_mixture_budget {ell N k : ℕ} (hk : k ≤ N) (hN : 0 < N)
    (P Q : ParameterizedLaw ell) (a t c C G : ℝ) (hc : 0 < c) (hG : 0 ≤ G)
    (hF0 : P.f0=Q.f0)
    (hPure : FisherSpectralBounds P a N t c C)
    (hPureGain : ∀ η∈doubledParameterBox a ell,G ≤ posteriorPositivePartHSSq P a N k t η)
    (hError : ∀ η∈doubledParameterBox a ell,
      matrixHSSq (fisherTime Q a N t η-fisherTime P a N t η) ≤ min ((c/2)^2) (G/4)) :
    FisherSpectralBounds Q a N t (c/2) (C+c/2) ∧
      ∀ η∈doubledParameterBox a ell,G/4 ≤ posteriorPositivePartHSSq Q a N k t η := by
  have h0 (η : ParameterSpace ell) : fisherInitial Q a η=fisherInitial P a η := by
    unfold fisherInitial
    rw [hF0]
  constructor
  · intro η hη
    obtain ⟨hi,ht⟩ := hPure η hη
    constructor
    · rw [h0]
      apply infoGram_spectral_hs_stable _ _ hc hi
      simp [matrixHSSq, sq_nonneg]
    · exact infoGram_spectral_hs_stable _ _ hc ht ((hError η hη).trans (min_le_left _ _))
  · intro η hη
    let p := posteriorP N k
    have hp₀ : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hp₁ : p ≤ 1 := by
      exact (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hk)
    let X := posteriorMatrixDifference Q a N k t η
    let Y := posteriorMatrixDifference P a N k t η
    have he : X-Y=p • (fisherTime Q a N t η-fisherTime P a N t η) := by
      dsimp only [X,Y,posteriorMatrixDifference,p]
      rw [h0,smul_sub]
      abel
    have hE : matrixHSSq (X-Y) ≤ G/4 := by
      rw [he,RieszChaos.Proofs.matrixHSSq_real_smul]
      refine (mul_le_of_le_one_left (matrixHSSq_nonneg _)
        (show p^2 ≤ 1 from (pow_le_pow_left₀ hp₀ hp₁ 2).trans_eq (by norm_num))).trans ?_
      exact (hError η hη).trans (min_le_right _ _)
    exact dense_short_positive_mixture X Y
      (RieszChaos.Proofs.dense_fisher_difference_selfAdjoint Q a t η)
      (RieszChaos.Proofs.dense_fisher_difference_selfAdjoint P a t η)
      hG (hPureGain η hη) hE

end RieszChaos.ProofsB
