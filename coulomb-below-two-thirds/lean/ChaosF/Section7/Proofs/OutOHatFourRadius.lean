module
public import ChaosF.Section7.Proofs.OutOHatFourIndex

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

theorem out_o_hat_four_aux_nonneg {N : ℕ} (F : Pred) (L : Restart N)
    (w : Fin 4→Phase) : 0≤out_o_mat_four_aux F L false w := by
  have hq : 0≤charge N := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hτ : 0≤scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR : 0≤scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hΘ (x z : Phase) : 0≤matrixTheta F N L.I.a x z := by
    unfold matrixTheta coarseB
    exact le_min zero_le_one (mul_nonneg (mul_nonneg hq hτ) (integral_nonneg fun _=>by positivity))
  unfold out_o_mat_four_aux matrixFourWeight
  split_ifs
  · exact mul_nonneg (hΘ _ _) (out_o_mat_near_nonneg F L false _ _)
  · exact le_rfl

theorem out_o_hat_four_actual_nonneg {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (κ z B : ℝ) (a : Fin 4→Fin N) (p : Config N×(Fin N→Pos)) :
    0≤out_o_hat_four_actual F L χ κ z B a p := by
  unfold out_o_hat_four_actual hatMatrixProbeTuple hatMatrixActualWeight
  split_ifs
  · exact mul_nonneg (div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
      (out_o_hat_four_aux_nonneg F L _)
  · exact le_rfl

theorem out_o_hat_four_radius {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (κ z y B : ℝ) (hκ : 0≤κ) (hz : 0<z) (hzy : z≤y) (hyz : y≤2*z)
    (a : Fin 4→Fin N) (p : Config N×(Fin N→Pos)) :
    out_o_hat_four_actual F L χ κ z B a p≤4*out_o_hat_four_actual F L χ κ y B a p := by
  have hy := hz.trans_le hzy
  have hq : 0≤charge N := inv_nonneg.mpr (Nat.cast_nonneg _)
  let g := fun (a : Fin 4→Fin N) => hatMatrixMask F L B (a 1) (a 0)
  by_cases h : hatMatrixTupleEvent (d := 2) F L χ (κ*z) g a p
  swap
  · have hu := out_o_hat_four_actual_nonneg F L χ κ y B a p
    have hzero : out_o_hat_four_actual F L χ κ z B a p = 0 := by
      unfold out_o_hat_four_actual hatMatrixProbeTuple
      exact ite_eq_right h
    rw [hzero]
    positivity
  have hm : hatMatrixTupleEvent (d := 2) F L χ (κ*y) g a p := by
    obtain ⟨ha,hg,hu,hf⟩ := h
    refine ⟨ha,hg,hu,?_⟩
    unfold hatMatrixFine at hf ⊢
    obtain ⟨hne,hf,t,ht,hr⟩ := hf
    refine ⟨hne,hf,t,ht,?_⟩
    exact hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzy hκ) zero_le_one)
  unfold out_o_hat_four_actual hatMatrixProbeTuple hatMatrixActualWeight
  rw [ite_eq_left h,ite_eq_left hm]
  have hcoef : charge N/z^2≤4*(charge N/y^2) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hz) (sq_pos_of_pos hy)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyz 2) hq]
  exact (mul_le_mul_of_nonneg_right hcoef (out_o_hat_four_aux_nonneg F L _)).trans_eq (by ring)

end ChaosF.Proofs
