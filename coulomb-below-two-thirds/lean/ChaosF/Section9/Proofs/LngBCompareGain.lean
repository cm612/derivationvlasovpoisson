module

public import ChaosF.Section9.Proofs.LongParams

/-! # A common saving for both score comparisons and the deferred impulse -/

@[expose] public section

namespace ChaosF.Proofs

theorem lngB_compare_gain (A B C a b : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ p t k J : ℝ, 0 ≤ p → 0 ≤ t → k ≤ B * p → J ≤ (N : ℝ) ^ (-a) * (k * t) →
        2 * C * (4 * (3 * (A * p) * (N : ℝ) ^ (-(1 / 100 : ℝ))) * t + J +
          4 * (3 * (B * p) * (N : ℝ) ^ (-(1 / 100 : ℝ)) + (N : ℝ) ^ (-b) * p) * t) ≤
          (N : ℝ) ^ (-c) * (p * t) := by
  let m := min (1 / 100 : ℝ) (min a b)
  have hm : 0 < m := lt_min (by norm_num) (lt_min ha hb)
  let K := 2 * C * (12 * A + B + 12 * B + 4)
  obtain ⟨N₀,hN₀⟩ := S9.lp_absorb K (m/2) (half_pos hm)
  refine ⟨m/2, half_pos hm, N₀, ?_⟩
  intro N hn hN p t k J hp ht hk hJ
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 := zero_lt_one.trans_le hn1
  let x := (N : ℝ) ^ (-m)
  have hx : 0 ≤ x := Real.rpow_nonneg hn0.le _
  have hlt (d : ℝ) (hd : m ≤ d) : (N : ℝ) ^ (-d) ≤ x :=
    Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hd)
  have h1 := hlt _ (min_le_left _ _)
  have h2 := hlt _ ((min_le_right _ _).trans (min_le_left a b))
  have h3 := hlt _ ((min_le_right _ _).trans (min_le_right a b))
  have hj : J ≤ x * (B * p * t) := hJ.trans <|
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk ht)
      (Real.rpow_nonneg hn0.le _)).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  calc
    _ ≤ 2 * C * (4 * (3 * (A * p) * x) * t + x * (B * p * t) +
          4 * (3 * (B * p) * x + x * p) * t) := by
            gcongr
    _ = K * x * (p * t) := by unfold K; ring
    _ ≤ (N : ℝ) ^ (m/2) * x * (p * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN₀ N hn) hx) (by positivity)
    _ = _ := by
      unfold x
      rw [← Real.rpow_add hn0, show m/2 + -m = -(m/2) by ring]

end ChaosF.Proofs
