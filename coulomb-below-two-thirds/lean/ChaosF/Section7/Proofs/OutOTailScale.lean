module

public import ChaosF.Section7.Proofs.OutOTailJoin

/-! # Scales for two colours and the three-label centring error -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

theorem out_o_tail_scales (C : ℝ) :
    ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (L : Restart N), L.Outer →
      3 ≤ N ∧ 0 < L.I.h ∧ L.I.h ≤ 1 ∧ charge N ≤ rr L ∧ rr L ≤ 1 ∧
      scLam N * (32*L.I.h/rr L^2) ≤ (N:ℝ)^3/2 ∧ C*L.I.h*rr L ≤ T0 L/2 ∧
      ∀ F : Pred, BetaRange F.E.β → F.E.ε N ≤ rr L/16 := by
  obtain ⟨n₁,h₁⟩ := pth_log_small C 0.217578 0 (by norm_num)
  obtain ⟨n₂,h₂⟩ := tasm_pow_le 16 (-700000) (-499000) (by norm_num)
  obtain ⟨n₃,h₃⟩ := out_o_far_scale 1 1 one_pos one_pos
  refine ⟨n₁+n₂+n₃+64,?_⟩
  intro N hn L ho
  have h64 : (64:ℝ) ≤ N := by exact_mod_cast (show 64 ≤ N by omega)
  have h1 : (1:ℝ) ≤ N := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hh : L.I.h = (N:ℝ)^(-0.219583:ℝ) := by rw [ho.1]; norm_num [sch1,powScale,eta]
  have hlam : scLam N = (N:ℝ)^(0.108759:ℝ) := by norm_num [scLam,powScale,eta]
  have hr : rr L = (N:ℝ)^(-0.4989675:ℝ) := by
    unfold rr dPlus
    rw [hh,hlam]
    conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add h0, ← Real.rpow_mul h0.le, ← Real.rpow_sub h0]
    congr 1
    norm_num
  have ht : T0 L = (N:ℝ)^(-0.5009725:ℝ) := by
    rw [T0,Restart.sq,hh,charge,← Real.rpow_neg_one,← Real.rpow_add h0,Real.sqrt_eq_rpow,
      ← Real.rpow_mul h0.le,scGam,powScale,← Real.rpow_add h0]
    congr 1
    norm_num [eta]
  obtain ⟨_,hq,hrd,hd,_⟩ := h₃ (N:=N) (by omega) L ho
  have hhh : L.I.h ≤ 1 := by rw [hh]; exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  refine ⟨by omega,by rw [hh]; positivity,hhh,hq,hrd.trans hd,?_,?_,?_⟩
  · rw [hh,hlam,hr,← mul_div_assoc,mul_left_comm,← Real.rpow_mul_natCast h0.le,
      ← Real.rpow_add h0, mul_div_assoc,← Real.rpow_sub h0]
    have hle := Real.rpow_le_rpow_of_exponent_le h1
      (show (0.108759:ℝ) + -0.219583 - -0.4989675 * (↑(2:ℕ):ℝ) ≤ 2 by norm_num)
    rw [Real.rpow_two] at hle
    nlinarith only [hle,mul_le_mul_of_nonneg_right h64 (sq_nonneg (N:ℝ))]
  · have hx := (div_le_iff₀ (Real.rpow_pos_of_pos h0 (0.217578:ℝ))).mp (h₁ N (by omega))
    simp only [pow_zero,mul_one] at hx
    rw [hh,hr,ht,mul_assoc,← Real.rpow_add h0]
    apply (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg h0.le _)).trans_eq
    rw [mul_assoc,← Real.rpow_add h0]
    norm_num
    ring
  intro F hβ
  have he : F.E.ε N ≤ powScale (-700000) N :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [eta]; linarith [hβ.1])
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 16),hr]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 16)).trans
    ((h₂ N (by omega)).trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [eta])))

end ChaosF.Proofs
