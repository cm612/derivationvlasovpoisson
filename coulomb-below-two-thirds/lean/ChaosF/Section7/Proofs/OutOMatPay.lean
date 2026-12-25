module

public import ChaosF.Section7.Proofs.OutOMatScales
public import ChaosF.Section7.Proofs.OutOMatFiveLocal

/-! # Paying the outer matrix contributions at the endpoint exponent -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

theorem out_o_mat_pay :
    ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (F : Pred) (L : Restart N), BetaRange F.E.β → L.Outer →
      let U := Real.sqrt (L.I.h/likelihoodScale N)
      scTau N*(N*scTau N^3*L.I.h*rr L) ≤ tiny L eta ∧
      scTau N*out_o_budget L ≤ tiny L eta ∧
      scTau N*(L.I.h/rr L * U * scTau N^2) ≤ tiny L eta ∧
      scTau N*(L.I.h^2 * out_o_mat_five_cost F L) ≤ tiny L eta := by
  obtain ⟨n₁,h₁⟩ := out_o_scale 1 0 one_pos
  obtain ⟨n₂,h₂⟩ := pth_log_small 1 0.001 0 (by norm_num)
  refine ⟨n₁+n₂+2,?_⟩
  intro N hn F L hβ ho U
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hh : L.I.h = (N:ℝ)^(-0.219583:ℝ) := by rw [ho.1]; norm_num [sch1,powScale,eta]
  have ht : scTau N = (N:ℝ)^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta]
  have hp : likelihoodScale N = (N:ℝ)^(0.100315:ℝ) := by norm_num [likelihoodScale,eta]
  have hr := out_o_mat_radius hn₀ L ho
  have hU : U = (N:ℝ)^(-0.159949:ℝ) := by
    unfold U
    rw [hh,hp,Real.sqrt_eq_rpow,← Real.rpow_sub hn₀,← Real.rpow_mul hn₀.le]
    norm_num
  have hT : tiny L eta = (N:ℝ)^(-0.119269:ℝ) := by
    rw [tiny,hp,hh,← Real.rpow_add hn₀,← Real.rpow_add hn₀]
    norm_num [eta]
  have hA : scTau N*(N*scTau N^3*L.I.h*rr L) = (N:ℝ)^(-0.1193265:ℝ) := by
    rw [ht,hh,hr,← Real.rpow_mul_natCast hn₀.le]
    conv_lhs => arg 2; arg 1; arg 1; arg 1; rw [← Real.rpow_one (N:ℝ)]
    simp only [← Real.rpow_add hn₀]
    norm_num
  refine ⟨by rw [hA,hT]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num),
    by simpa only [pow_zero,one_mul,out_o_budget] using h₁ (N:=N) (by omega) L ho,?_,?_⟩
  · rw [hT,hU,hh,hr,ht,← Real.rpow_mul_natCast hn₀.le,← Real.rpow_sub hn₀]
    simp only [← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  let X := (N:ℝ)^(-0.120269:ℝ)
  have hsmall : X+X ≤ tiny L eta := by
    have hx := (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ (0.001:ℝ))).mp (h₂ N (by omega))
    rw [pow_zero,mul_one] at hx
    have he : (N:ℝ)^((0.001):ℝ)*X = tiny L eta := by
      unfold X
      rw [hT,← Real.rpow_add hn₀]
      norm_num
    rw [← he]
    have hX : 0 ≤ X := Real.rpow_nonneg hn₀.le _
    linarith only [mul_le_mul_of_nonneg_right hx hX]
  unfold out_o_mat_five_cost
  rw [mul_add,mul_add]
  refine (add_le_add ?_ ?_).trans hsmall
  · rw [mul_left_comm,hA,hh,← Real.rpow_mul_natCast hn₀.le,← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  change scTau N*(L.I.h^2 * (likelihoodScale N*(charge N/((N:ℝ)^(-F.E.β))^2)*U)) ≤ X
  rw [ht,hh,hp,hU,charge,← Real.rpow_neg_one,← Real.rpow_mul_natCast hn₀.le,
    ← Real.rpow_mul_natCast hn₀.le,← Real.rpow_sub hn₀]
  simp only [← Real.rpow_add hn₀]
  exact Real.rpow_le_rpow_of_exponent_le hn₁ (by push_cast; linarith [hβ.2])

end ChaosF.Proofs
