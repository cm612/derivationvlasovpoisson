module

public import RieszChaos.ProofsB.InfoGram.SpectralMixture

/-! # Transfer full Fisher separation under small initial and time errors -/

@[expose] public section
namespace RieszChaos.ProofsB
open Matrix Set

private theorem fixed_matrix_triangle_sq {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matrixHSSq (X+Y) ≤ 2*(matrixHSSq X+matrixHSSq Y) := by
  unfold matrixHSSq
  simp only [Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_add_distrib,Matrix.add_apply]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  nlinarith [sq_nonneg (X i j-Y i j)]

theorem fixed_full_fisher_small_error {ell N : ℕ} {a t c C G : ℝ} (hc : 0<c) (hG : 0≤G)
    (P Q : ParameterizedLaw ell) (hS : FisherSpectralBounds P a N t c C)
    (hGain : ∀ η∈doubledParameterBox a ell,G≤posteriorFullHSSq P a N t η)
    (hErr : ∀ η∈doubledParameterBox a ell,
      matrixHSSq (fisherInitial Q a η-fisherInitial P a η) ≤ min ((c/2)^2) (G/16) ∧
      matrixHSSq (fisherTime Q a N t η-fisherTime P a N t η) ≤ min ((c/2)^2) (G/16)) :
    FisherSpectralBounds Q a N t (c/2) (C+c/2) ∧
    ∀ η∈doubledParameterBox a ell,G/4≤posteriorFullHSSq Q a N t η := by
  refine ⟨?_,?_⟩
  · intro η hη
    obtain ⟨h₀,h₁⟩ := hS η hη
    obtain ⟨he₀,he₁⟩ := hErr η hη
    exact ⟨infoGram_spectral_hs_stable _ _ hc h₀ (he₀.trans (min_le_left _ _)),
      infoGram_spectral_hs_stable _ _ hc h₁ (he₁.trans (min_le_left _ _))⟩
  · intro η hη
    let X := fisherTime Q a N t η-fisherInitial Q a η
    let Y := fisherTime P a N t η-fisherInitial P a η
    let A := fisherTime Q a N t η-fisherTime P a N t η
    let B := fisherInitial Q a η-fisherInitial P a η
    have hAB : X-Y=A+(-B) := by dsimp [X,Y,A,B]; abel
    have hneg : matrixHSSq (-B)=matrixHSSq B := by simp [matrixHSSq,Matrix.neg_apply]
    obtain ⟨he₀,he₁⟩ := hErr η hη
    have he : matrixHSSq (X-Y)≤G/4 := by
      rw [hAB]
      refine (fixed_matrix_triangle_sq _ _).trans ?_
      rw [hneg]
      have hb := he₀.trans (min_le_right _ _)
      have ha := he₁.trans (min_le_right _ _)
      change matrixHSSq B≤G/16 at hb
      change matrixHSSq A≤G/16 at ha
      linarith
    have he' : matrixHSSq (Y-X)≤G/4 := by
      rw [show Y-X= -(X-Y) by abel]
      have heq : matrixHSSq (-(X-Y))=matrixHSSq (X-Y) := by simp only [matrixHSSq,Matrix.neg_apply,neg_sq]
      rwa [heq]
    have h := fixed_matrix_triangle_sq X (Y-X)
    rw [show X+(Y-X)=Y by abel] at h
    change G/4≤matrixHSSq X
    have hg := hGain η hη
    change G≤matrixHSSq Y at hg
    linarith

end RieszChaos.ProofsB
