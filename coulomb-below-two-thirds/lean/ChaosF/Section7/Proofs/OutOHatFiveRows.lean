module
public import ChaosF.Section7.Proofs.OutOHatFiveSetup
public import ChaosF.Section7.Proofs.OutOHatFiveIndex
public import ChaosF.Section7.Proofs.ArrTubeRows
public import ChaosF.Section7.Proofs.MatrixThetaShift

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem out_o_hat_five_rows {N : ℕ} (F : Pred) (L : Restart N) {pad Cf cf : ℝ}
    (h : arr_WindowSetup F L.I.a N pad Cf cf) (hN : 2≤N) (Zh : Config N) (ξ : Fin N→Pos)
    (hξ : ∀ i,‖ξ i‖≤1) (S S' : Finset (Fin N)) (hS : S⊆S') (A : ℝ)
    (hco : F.Coarse L.I.a Zh 20 A S') :
    ∀ i∈S,∑ j∈S.erase i,Tw F L false (shift Zh ξ) (Icc F.α F.θ) i j ≤729*A := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hdist (i : Fin N) : ‖shift Zh ξ i - Zh i‖≤scRf N := by
    unfold shift
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    have he : ((Zh i).1-scRf N • ξ i)-(Zh i).1=-(scRf N • ξ i) := by abel
    rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    exact max_le (mul_le_of_le_one_right hR.le (hξ i)) hR.le
  have hθ (i j : Fin N) :
      Tw F L false (shift Zh ξ) (Icc F.α F.θ) i j≤729*Tw F L false Zh (Icc F.α F.θ) i j := by
    simp only [matrix_theta_eq]
    have hi := matrix_theta_shift h (Zh i) (shift Zh ξ i) (shift Zh ξ j) (hdist i)
    have hj := matrix_theta_shift h (Zh j) (shift Zh ξ j) (Zh i) (hdist j)
    rw [matrix_theta_symm F N L.I.a (shift Zh ξ j), matrix_theta_symm F N L.I.a (Zh j)] at hj
    change matrixTheta F N L.I.a (shift Zh ξ i) (shift Zh ξ j) ≤ 729*matrixTheta F N L.I.a (Zh i) (Zh j)
    exact hi.trans ((mul_le_mul_of_nonneg_left hj (by norm_num)).trans_eq (by ring))
  intro i hi
  have H := Finset.sum_le_sum (s:=S.erase i) (fun j _=>hθ i j)
  rw [←Finset.mul_sum] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ (Finset.subset_univ _))
    (fun j _ _=>out_o_tw_nonneg ..)).trans ?_
  exact (arr_tube_rows_of_coarse hN F L false Zh A S S' hS hco).1 i hi

end ChaosF.Proofs
