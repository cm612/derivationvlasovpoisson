module

public import RieszChaos.Information.PosteriorMeasure

/-! # A frame bound from the Gram matrix bound -/

@[expose] public section

namespace RieszChaos.ProofsB

open scoped InnerProductSpace

/-- An upper Loewner bound on the Gram matrix gives the square sum of the frame coefficients. -/
theorem varSup_gram_frame {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ell : ℕ} (v : Fin ell → E) (B : ℝ) (hb : 0 ≤ B)
    (hv : matrixLoewnerLE (fun i j => inner ℝ (v i) (v j)) (B • 1)) (x : E) :
    ∑ i, (inner ℝ (v i) x)^2 ≤ B * ‖x‖^2 := by
  let a : EuclideanSpace ℝ (Fin ell) := WithLp.toLp 2 (fun i => inner ℝ (v i) x)
  let y : E := ∑ i, a i • v i
  let d : ℝ := ∑ i, (a i)^2
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner : inner ℝ y x = d := by
    simp only [y, d, sum_inner, real_inner_smul_left, pow_two]
    rfl
  have hquad : ‖y‖^2 = matrixQuad (fun i j => inner ℝ (v i) (v j)) a := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [y, matrixQuad, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
    ring
  have hnorm : ‖y‖^2 ≤ B*d := by
    rw [hquad]
    exact (hv a).trans_eq (matrixQuad_smul_one B a)
  have hcs : d ≤ ‖y‖ * ‖x‖ := by
    rw [← hinner]
    exact (le_abs_self _).trans (abs_real_inner_le_norm y x)
  change d ≤ B * ‖x‖^2
  rcases hd.eq_or_lt with h | h
  · rw [← h]
    positivity
  have hmul : d*d ≤ (B*‖x‖^2)*d := calc
    _ ≤ (‖y‖*‖x‖)^2 := by simpa only [pow_two] using pow_le_pow_left₀ hd hcs 2
    _ = ‖y‖^2*‖x‖^2 := mul_pow _ _ 2
    _ ≤ (B*d)*‖x‖^2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
    _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_right h).mp hmul

end RieszChaos.ProofsB
