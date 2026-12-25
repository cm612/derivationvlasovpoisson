module

public import RieszChaos.ProofsB.InfoGram.Transport

/-! # Quadratic-form comparison for an information Gram matrix -/

@[expose] public section
namespace RieszChaos
open MeasureTheory

/-- The quadratic form is the integral of the square of the combined score. -/
theorem infoGram_quad_integral {ell : ℕ} (μ : Measure Phase) (w : Fin ell → Phase → ℝ)
    (hi : ∀ i j, Integrable (fun z => w i z * w j z) μ) (v : ParameterSpace ell) :
    matrixQuad (fun i j => ∫ z, w i z * w j z ∂μ) v =
      ∫ z, (∑ i, v i * w i z)^2 ∂μ := by
  let g (i j : Fin ell) (z : Phase) := v i * (w i z * w j z) * v j
  have hg (i j : Fin ell) : Integrable (g i j) μ := ((hi i j).const_mul _).mul_const _
  calc
    _ = ∑ i : Fin ell, ∑ j : Fin ell, ∫ z, g i j z ∂μ := by
      unfold matrixQuad
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      dsimp only [g]
      rw [integral_mul_const, integral_const_mul]
      ring
    _ = ∫ z, ∑ i : Fin ell, ∑ j : Fin ell, g i j z ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))]
      exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => hg i j)).symm)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by dsimp [g]; ring))

/-- A common frame bound for the pulled-back combinations controls the
Fisher spectra with exactly the same constants. -/
theorem infoGram_spectral_of_frame {ell : ℕ} (μ : Measure Phase) (w : Fin ell → Phase → ℝ)
    (hi : ∀ i j, Integrable (fun z => w i z * w j z) μ) (c C : ℝ)
    (hframe : ∀ v : ParameterSpace ell,
      c * (∑ i, (v i)^2) ≤ ∫ z, (∑ i, v i*w i z)^2 ∂μ)
    (hframe' : ∀ v : ParameterSpace ell,
      (∫ z, (∑ i, v i*w i z)^2 ∂μ) ≤ C*(∑ i, (v i)^2)) :
    matrixSpectralBounds c C (fun i j => ∫ z, w i z * w j z ∂μ) := by
  constructor
  · intro v
    rw [matrixQuad_smul_one, infoGram_quad_integral μ w hi]
    exact hframe v
  · intro v
    rw [matrixQuad_smul_one, infoGram_quad_integral μ w hi]
    exact hframe' v

end RieszChaos
