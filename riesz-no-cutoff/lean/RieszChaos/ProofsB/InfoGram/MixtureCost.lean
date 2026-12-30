module

public import RieszChaos.ProofsB.InfoGram.Mixture

/-! # From entrywise mixture error to Hilbert–Schmidt cost -/

@[expose] public section
namespace RieszChaos

/-- For the `m^6` score coordinates, entrywise error of order `m^18/N`
costs order `m^24/N` in Hilbert–Schmidt norm, with no hidden dimension
factor. The conclusion is the corresponding squared estimate. -/
theorem infoGram_mixture_HS_bound {ell : ℕ} (A B : Matrix (Fin ell) (Fin ell) ℝ)
    (K C m N : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hm : 0 ≤ m) (hN : 0 < N)
    (hell : (ell : ℝ) ≤ K*m^6)
    (hentry : ∀ i j, |A i j-B i j| ≤ C*m^18/N) :
    matrixHSSq (A-B) ≤ (K*C*m^24/N)^2 := by
  let E := C*m^18/N
  have hE : 0 ≤ E := by unfold E; positivity
  calc
    _ = ∑ i : Fin ell, ∑ j : Fin ell, (A i j-B i j)^2 := by
      simp only [matrixHSSq,Matrix.sub_apply]
    _ ≤ ∑ _i : Fin ell, ∑ _j : Fin ell, E^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
    _ = (ell : ℝ)^2*E^2 := by simp; ring
    _ ≤ (K*m^6)^2*E^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hell 2) (sq_nonneg _)
    _ = _ := by unfold E; ring

end RieszChaos
