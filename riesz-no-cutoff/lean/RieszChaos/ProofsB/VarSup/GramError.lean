module

public import RieszChaos.Information.PosteriorMeasure
public import RieszChaos.Infra.Schatten

/-! # Error in approximating the Fisher difference by the first-order term -/

@[expose] public section
namespace RieszChaos.ProofsB
open scoped InnerProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ell : ℕ}

noncomputable def varSupGram (v : Fin ell → E) : Matrix (Fin ell) (Fin ell) ℝ :=
  fun i j => inner ℝ (v i) (v j)

noncomputable def varSupMatrix (v : Fin ell → E) (A : E →L[ℝ] E) :
    Matrix (Fin ell) (Fin ell) ℝ := fun i j => inner ℝ (v i) (A (v j))

private theorem sum_error (A B : Matrix (Fin ell) (Fin ell) ℝ) :
    matrixHSSq (A+B) ≤ 2*(matrixHSSq A + matrixHSSq B) := by
  unfold matrixHSSq
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j - B i j)]

/-- The two errors are measured in the original score coordinates. -/
theorem varSup_gram_error (v : Fin ell → E) (U J : E →L[ℝ] E)
    (H : Matrix (Fin ell) (Fin ell) ℝ) (K M : ℝ)
    (hk : matrixHSSq (H - varSupGram (fun i => U (v i))) ≤ K)
    (hm : matrixHSSq (varSupMatrix v (U† * U - 1 + J)) ≤ M) :
    matrixHSSq (H - varSupGram v - varSupMatrix v (-J)) ≤ 2*(K+M) := by
  have he : H - varSupGram v - varSupMatrix v (-J) =
      (H - varSupGram (fun i => U (v i))) + varSupMatrix v (U† * U - 1 + J) := by
    ext i j
    change H i j - inner ℝ (v i) (v j) - inner ℝ (v i) (-(J (v j))) =
      H i j - inner ℝ (U (v i)) (U (v j)) +
      inner ℝ (v i) ((U†) (U (v j)) - v j + J (v j))
    rw [inner_add_right, inner_sub_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    ring
  rw [he]
  exact (sum_error _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hk hm) (by norm_num))

end RieszChaos.ProofsB
