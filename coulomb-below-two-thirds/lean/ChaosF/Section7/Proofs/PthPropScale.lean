module

public import ChaosF.Section7.Proofs.PthPropTime

/-! # The exterior and repeated-edge terms have a common power saving -/

@[expose] public section

namespace ChaosF.Proofs

open S7

theorem pth_prop_scale {N : ℕ} (hN : 2 ≤ N) (L : Restart N) (h : L.Outer ∨ L.InnerL) :
    L.Ltime * (N * scTau N ^ 3 * L.sq) ≤ tiny L (1/100) ∧
    L.Ltime * scTau N ^ 2 ≤ tiny L (1/100) ∧
    L.Ltime * (N * scTau N * (charge N * scTau N + charge N * scTau N * L.I.h / scRf N)) ≤
      2 * tiny L (1/100) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  obtain ⟨ht,hth,_,_,hh₁,_⟩ := pth_prop_time hN L h
  have hh := ht.trans_le hth
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hp _
  have hr : 0 < scRf N := Real.rpow_pos_of_pos hp _
  have hq : 0 < charge N := by unfold charge; positivity
  let a := (N:ℝ) ^ (-(1/100:ℝ)) * likelihoodScale N
  have ha : 0 ≤ a := by unfold a likelihoodScale; positivity
  have hcost (x : ℝ) (hx : x ≤ a) : L.Ltime * x ≤ tiny L (1/100) :=
    (mul_le_mul_of_nonneg_left hx ht.le).trans
      ((mul_le_mul_of_nonneg_right hth ha).trans_eq (by unfold a tiny; ring))
  have hs : scTau N ^ 2 ≤ a := by
    unfold a likelihoodScale scTau powScale
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  refine ⟨hcost _ ?_,hcost _ hs,?_⟩
  · refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hh₁ hq.le)) (by positivity : 0 ≤ (N:ℝ)*scTau N^3)).trans ?_
    unfold a likelihoodScale charge sch1 scTau powScale
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hp, ← Real.rpow_mul hp.le,
      ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  · rw [mul_add, mul_add, two_mul]
    apply add_le_add <;> apply hcost
    · have hi : (N:ℝ) * charge N = 1 := by unfold charge; exact mul_inv_cancel₀ hp.ne'
      rw [show (N:ℝ)*scTau N*(charge N*scTau N) = (N:ℝ)*charge N*scTau N^2 by ring, hi, one_mul]
      exact hs
    · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh₁ (mul_nonneg hq.le hτ.le)) hr.le)
        (by positivity : 0 ≤ (N:ℝ) * scTau N)).trans ?_
      have hi : (N:ℝ) * charge N = 1 := by unfold charge; exact mul_inv_cancel₀ hp.ne'
      rw [show (N:ℝ)*scTau N*(charge N*scTau N*sch1 N/scRf N) =
        (N:ℝ)*charge N*(scTau N ^ 2 * sch1 N / scRf N) by ring,hi,one_mul]
      unfold a likelihoodScale sch1 scTau scRf powScale
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
        ← Real.rpow_sub hp, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

end ChaosF.Proofs
