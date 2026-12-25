module

public import RieszChaos.Infra.Schatten
public import RieszChaos.Information.PosteriorMeasure

/-! # Hilbert–Schmidt compression to a finite family with a frame bound -/

@[expose] public section
namespace RieszChaos.ProofsB

open scoped InnerProduct InnerProductSpace

private theorem varSup_adjoint_square_sum {E ι : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (e : HilbertBasis ι ℝ E) (R : E →L[ℝ] E) (hR : Summable fun i => ‖R (e i)‖^2) :
    (Summable fun i => ‖(R†) (e i)‖^2) ∧
      (∑' i, ‖(R†) (e i)‖^2) = ∑' i, ‖R (e i)‖^2 := by
  let a (i j : ι) := ‖⟪e j, R (e i)⟫_ℝ‖^2
  have hslice (i : ι) : Summable (a i) := e.summable_norm_inner_sq (R (e i))
  have hrow (i : ι) : (∑' j, a i j) = ‖R (e i)‖^2 := e.tsum_norm_inner_sq (R (e i))
  have houter : Summable fun i => ∑' j, a i j := by simpa only [hrow] using hR
  have hprod : Summable (Function.uncurry a) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry a) (fun _ => sq_nonneg _)).2 ?_
    exact ⟨hslice, houter⟩
  have hcol (j : ι) : (∑' i, a i j) = ‖(R†) (e j)‖^2 := by
    calc
      _ = ∑' i, ‖⟪e i, (R†) (e j)⟫_ℝ‖^2 := by
        refine tsum_congr fun i => ?_
        unfold a
        rw [← ContinuousLinearMap.adjoint_inner_left R (e i) (e j), real_inner_comm]
      _ = _ := e.tsum_norm_inner_sq _
  constructor
  · have hs : Summable (fun j => ∑' i, a i j) := hprod.prod_symm.prod
    simpa only [hcol] using hs
  · simpa only [hcol,hrow] using hprod.tsum_comm

theorem varSup_compression {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ell : ℕ} (v : Fin ell → E) (B : ℝ) (hb : 0 ≤ B)
    (hv : ∀ x, ∑ i, (inner ℝ (v i) x)^2 ≤ B * ‖x‖^2)
    (R : E →L[ℝ] E) (hR : IsHilbertSchmidt R) :
    matrixHSSq (fun i j => inner ℝ (v i) (R (v j))) ≤ B^2 * hsNormSq R hR := by
  let ι := (hsBasisData R hR).1
  let e : HilbertBasis ι ℝ E := hsBasis R hR
  obtain ⟨hAdj,hEq⟩ := varSup_adjoint_square_sum e R (hsBasis_summable R hR)
  let a (j : Fin ell) (i : ι) := ‖⟪e i, R (v j)⟫_ℝ‖^2
  have ha (j : Fin ell) : Summable (a j) := e.summable_norm_inner_sq (R (v j))
  have hrow (i : ι) : (∑ j, a j i) ≤ B * ‖(R†) (e i)‖^2 := by
    calc
      _ = ∑ j, (inner ℝ (v j) ((R†) (e i)))^2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold a
        rw [← ContinuousLinearMap.adjoint_inner_left R (v j) (e i), real_inner_comm,
          Real.norm_eq_abs, sq_abs]
      _ ≤ _ := hv _
  have hsum : (∑ j, ‖R (v j)‖^2) ≤ B * hsNormSq R hR := by
    calc
      _ = ∑ j, ∑' i, a j i := Finset.sum_congr rfl fun j _ =>
        (e.tsum_norm_inner_sq (R (v j))).symm
      _ = ∑' i, ∑ j, a j i :=
        (Summable.tsum_finsetSum (s := Finset.univ) (f := a) (fun j _ => ha j)).symm
      _ ≤ ∑' i, B * ‖(R†) (e i)‖^2 :=
        Summable.tsum_le_tsum hrow (summable_sum (s := Finset.univ) (fun j _ => ha j)) (hAdj.mul_left B)
      _ = _ := by rw [tsum_mul_left, hEq]; rfl
  unfold matrixHSSq
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j : Fin ell, B * ‖R (v j)‖^2 := Finset.sum_le_sum fun j _ => hv (R (v j))
    _ = B * (∑ j : Fin ell, ‖R (v j)‖^2) := by rw [Finset.mul_sum]
    _ ≤ B * (B * hsNormSq R hR) := mul_le_mul_of_nonneg_left hsum hb
    _ = _ := by rw [pow_two, mul_assoc]

end RieszChaos.ProofsB
