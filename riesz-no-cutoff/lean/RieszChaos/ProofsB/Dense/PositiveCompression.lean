module

public import RieszChaos.ProofsB.Dense.PositiveDistance

/-! # Principal compression never increases positive-part information -/

@[expose] public section
namespace RieszChaos.Proofs
open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem dense_sum_embedding_le {m n : ℕ} (e : Fin m ↪ Fin n)
    (f : Fin n→ℝ) (hf : ∀ i, 0≤f i) :
    (∑ i, f (e i)) ≤ ∑ i, f i := by
  rw [← Finset.sum_map]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro i _ _
  exact hf i

/-- Frobenius contraction for a principal submatrix. -/
theorem dense_hs_compression {m n : ℕ} (e : Fin m ↪ Fin n) (X : Mat n) :
    matrixHSSq (X.submatrix e e) ≤ matrixHSSq X := by
  unfold matrixHSSq
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, X (e i) j ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact dense_sum_embedding_le e _ (fun j=>sq_nonneg (X (e i) j))
    _ ≤ _ := dense_sum_embedding_le e (fun i=>∑ j, X i j ^ 2)
      (fun _=>Finset.sum_nonneg fun _ _=>sq_nonneg _)

/-- The nearest negative-semidefinite matrix remains negative-semidefinite
after taking a principal submatrix. This proves monotonicity of the
positive HS norm without needing eigenvalue interlacing. -/
theorem dense_positive_compression {m n : ℕ} (e : Fin m ↪ Fin n) (X : Mat n)
    (hX : IsSelfAdjoint X) :
    matrixHSSq (matrixPositivePart (X.submatrix e e)) ≤ matrixHSSq (matrixPositivePart X) := by
  have hQ : (X⁻).PosSemidef := (CFC.negPart_nonneg X).posSemidef
  have hX' : (X.submatrix e e).IsHermitian := (show X.IsHermitian from hX).submatrix e
  have H := dense_positive_min_sq (X.submatrix e e) ((X⁻).submatrix e e) hX' (hQ.submatrix e)
  have hSplit : matrixPositivePart X = X + X⁻ :=
    sub_eq_iff_eq_add.mp (CFC.posPart_sub_negPart X hX)
  have he : (X.submatrix e e) + ((X⁻).submatrix e e) = (matrixPositivePart X).submatrix e e := by
    rw [hSplit]
    rfl
  rw [he] at H
  exact H.trans (dense_hs_compression e _)

end RieszChaos.Proofs
