module

public import ChaosF.Section7.Proofs.OutOHatDirect
public import ChaosF.Section7.Proofs.OutOHatGSecond
public import ChaosF.Section7.Proofs.OutOHatTail

/-! # Both placements of the past force on translated visits -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set

theorem out_o_hat_grep (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a) :
    arr_hat_On P Bs T pad Cf cf a χ (out_o_hat_Repeat κ) := by
  have hf := out_o_hat_gfirst P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  have hs := out_o_hat_gsecond P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  refine out_o_hat_raise (out_o_hat_collect hf hs) 3 1 0 0 (by norm_num) ?_
  intro N _ F L Z y Λ A B _ S₀ S h ho _ _ _ hpoly hdata z hz
  obtain ⟨⟨Y,hy,_,_,h₁⟩,M,hm,_,_,h₂⟩ := hdata
  unfold out_o_Grep
  rw [out_o_sum_add,out_o_sum_mul]
  apply le_trans (add_le_add (h₁ z hz)
    (mul_le_mul_of_nonneg_left (h₂ z hz) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← mul_assoc,← add_mul]
  rw [pow_zero,pow_one,mul_one] at hpoly
  exact mul_le_mul_of_nonneg_right (by linarith [hy.2,hm.2]) (sq_nonneg _)

theorem out_o_hat_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ _ c _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), scTau L.nn *
        out_o_sum F L false Z y κ z S (fun i _ k =>
          max 0 (‖jimp F L χ L.I.a Z i‖ - T0 L) +
          max 0 (‖jimp F L χ L.I.a Z k‖ - T0 L) + Drow F L false Z i + Drow F L false Z k)
          ≤ tiny L c :=
  out_o_hat_tail_test P hP Bs T pad Cf cf κ a χ hχ hκ ha
    (out_o_hat_grep P hP Bs T pad Cf cf κ (a+1+1) χ hχ hκ (by linarith))

end ChaosF.Proofs
