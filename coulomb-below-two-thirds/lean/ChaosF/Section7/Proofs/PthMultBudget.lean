module

public import ChaosF.Section7.Proofs.PthMultScale
public import ChaosF.Section7.Proofs.PthInnerGain
public import ChaosF.Section7.Proofs.PthRegularFlow

/-! # Absorbing the logarithmic factors of the changed rows -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

theorem pth_mult_budget (A Cf C : ℝ) (m : ℕ) (hA : 0 ≤ A) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ L : Restart N, L.Outer ∨ L.InnerL →
      0 ≤ L.I.P → 0 ≤ C * logScale N ^ m → ∀ E : Env,
      let D := C * logScale N ^ m
      2 * (A * (8 * logScale N) * (8 * (1 + |Cf|) * D^2 * L.I.P * (D * sStar2 E N)) +
        A * (8 * logScale N) * (D * (N * L.ℓ * scRho N * (ff N * GG N ^ 4)))) ≤
      ((1 + 128 * A * (1 + |Cf|) * |C|^3) * logScale N ^ (1 + m*3)) *
        (L.I.P * sStar2 E N) + tiny L (1/100) := by
  obtain ⟨N₀,h₀⟩ := pth_inner_absorb (16*A*C) (1+m) (by norm_num : (0:ℝ) < 3/100)
  refine ⟨N₀,?_⟩
  intro N hn hN L hl hP hD E D
  have hlog := zero_lt_one.trans_le (st_logScale_one hN)
  have hC := nonneg_of_mul_nonneg_left hD (pow_pos hlog m)
  have hs : 0 ≤ sStar2 E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [abs_of_nonneg hC,add_mul,add_mul]
    refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
    unfold D
    rw [pow_add, pow_one, pow_mul]
    ring
  · have hh := (pth_regular_flow_scales hN L hl).1
    refine le_trans ?_ (h₀ N hn hN L hh.le (1/100) (by norm_num))
    have ht : N * L.ℓ * scRho N * (ff N * GG N ^ 4) ≤ tiny L (3/100) := by
      refine (pth_mult_scale hN L hl).trans_eq ?_
      unfold tiny powScale
      norm_num [eta]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht hD) (by positivity)) (by positivity)) (le_of_eq ?_)
    rw [pow_add, pow_one]
    ring

end ChaosF.Proofs
