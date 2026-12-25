module

public import ChaosF.Section7.RestartDefs

/-! # The tube bound above the largest radius in the parameter grid -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S6 S7

theorem arr_tube_large {N : ℕ} (hn : 2 ≤ N) (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S : Finset (Fin N)) (κ z y : ℝ)
    (hβ : BetaRange F.E.β) (hz : F.E.ε N ≤ z) (hy : (N : ℝ) < y)
    (B : Fin N → Prop) [DecidablePred B] :
    ∑ i ∈ S.filter B, ∑ j ∈ S.erase i, Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j ≤
      (N : ℝ) * scTau N * y ^ 3 := by
  classical
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ : (0 : ℝ) < N := zero_lt_one.trans_le hn₁
  have hinv : (N : ℝ)⁻¹ ≤ z := by
    refine le_trans ?_ hz
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hβ.2])
  have hz₀ : 0 < z := (inv_pos.mpr hn₀).trans_le hinv
  have hweight : charge N / z ^ 2 ≤ (N : ℝ) := by
    calc
      _ ≤ charge N / ((N : ℝ)⁻¹)^2 :=
        div_le_div_of_nonneg_left (by unfold charge; positivity)
          (pow_pos (inv_pos.mpr hn₀) _) (pow_le_pow_left₀ (inv_nonneg.mpr hn₀.le) hinv _)
      _ = _ := by unfold charge; field_simp
  have hw (i j : Fin N) : Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j ≤ (N : ℝ) := by
    unfold Ww
    split_ifs
    · exact hweight
    · exact hn₀.le
  have hc (A : Finset (Fin N)) : (A.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin N)
  have hrow (i : Fin N) : ∑ j ∈ S.erase i, Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j ≤ (N : ℝ)^2 := by
    calc
      _ ≤ ∑ _j ∈ S.erase i, (N : ℝ) := sum_le_sum fun j _ => hw i j
      _ = ((S.erase i).card : ℝ) * (N : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by simpa only [pow_two] using mul_le_mul_of_nonneg_right (hc (S.erase i)) hn₀.le
  have hτ : 1 ≤ (N : ℝ) * scTau N := by
    rw [mul_comm]
    apply (inv_le_iff_one_le_mul₀ hn₀).mp
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  calc
    _ ≤ ∑ _i ∈ S.filter B, (N : ℝ)^2 := sum_le_sum fun i _ => hrow i
    _ = ((S.filter B).card : ℝ) * (N : ℝ)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ)^3 := by simpa only [pow_succ', pow_two] using
      mul_le_mul_of_nonneg_right (hc (S.filter B)) (sq_nonneg (N : ℝ))
    _ ≤ y^3 := pow_le_pow_left₀ hn₀.le hy.le 3
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (hn₀.trans hy).le _) hτ

end ChaosF.Proofs
