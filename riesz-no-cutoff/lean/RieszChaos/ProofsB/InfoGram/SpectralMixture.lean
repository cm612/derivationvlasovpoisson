module

public import RieszChaos.ProofsB.InfoGram.MixtureCost
public import RieszChaos.ProofsB.InfoGram.Spectral

/-! # Stable spectral bounds after the optional mixture -/

@[expose] public section
namespace RieszChaos

/-- Cauchy–Schwarz on all entries compares the quadratic form to the
Frobenius norm without a dimension factor. -/
theorem infoGram_quad_hs {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ)
    (v : ParameterSpace ell) :
    (matrixQuad A v)^2 ≤ matrixHSSq A * (∑ i, (v i)^2)^2 := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (Finset.univ : Finset (Fin ell × Fin ell)))
    (f := fun p => A p.1 p.2) (g := fun p => v p.1*v p.2)
  simp only [Fintype.sum_prod_type] at H
  have h₁ : matrixQuad A v = ∑ i, ∑ j, A i j*(v i*v j) := by
    unfold matrixQuad
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have h₂ : (∑ i : Fin ell, ∑ j : Fin ell, (v i*v j)^2) = (∑ i, (v i)^2)^2 := by
    simp_rw [mul_pow,← Finset.mul_sum]
    rw [← Finset.sum_mul,sq]
  rw [h₂] at H
  rw [h₁]
  exact H

/-- An entrywise mixture does not deteriorate common spectral bounds if
its squared Hilbert–Schmidt error is below the square of half the lower
spectral constant. -/
theorem infoGram_spectral_hs_stable {ell : ℕ} (A H : Matrix (Fin ell) (Fin ell) ℝ)
    {c C : ℝ} (hc : 0 < c) (hs : matrixSpectralBounds c C H)
    (hh : matrixHSSq (A-H) ≤ (c/2)^2) :
    matrixSpectralBounds (c/2) (C+c/2) A := by
  have hdiff (v : ParameterSpace ell) :
      |matrixQuad A v-matrixQuad H v| ≤ (c/2)*(∑ i,(v i)^2) := by
    have hd : matrixQuad (A-H) v = matrixQuad A v-matrixQuad H v := by
      simp only [matrixQuad,Matrix.sub_apply,Finset.mul_sum,sub_mul,mul_sub,Finset.sum_sub_distrib]
    have h := (infoGram_quad_hs (A-H) v).trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
    rw [hd,← mul_pow,← sq_abs (matrixQuad A v-matrixQuad H v)] at h
    have hnn : 0 ≤ (c/2)*(∑ i,(v i)^2) := by positivity
    exact (sq_le_sq₀ (abs_nonneg _) hnn).mp h
  constructor
  · intro v
    have h := (abs_le.mp (hdiff v)).1
    have g := hs.1 v
    rw [matrixQuad_smul_one] at g ⊢
    nlinarith
  · intro v
    have h := (abs_le.mp (hdiff v)).2
    have g := hs.2 v
    rw [matrixQuad_smul_one] at g ⊢
    nlinarith

end RieszChaos
