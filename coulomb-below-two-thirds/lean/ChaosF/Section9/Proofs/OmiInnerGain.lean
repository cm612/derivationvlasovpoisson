module

public import ChaosF.Section9.Proofs.LongParams

/-! # Power gain for inner omitted-pair work and its cutoff error -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eb)
open S9

theorem omi_inner_gain (T CR Cf c : ℝ) (hT : 0 < T) (_hr : 1 ≤ CR)
    (hf : 0 < Cf) (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      (T + 1) * ((N : ℝ) ^ (-c) * likelihoodScale N) +
          T * (charge N * ((CR * likelihoodScale N) ^ 2 * (2 * Cf * (dm N ^ 2)⁻¹))) ≤
        (N : ℝ) ^ (-c') * likelihoodScale N := by
  let δ : ℝ := 117239 * eta
  let q := min c δ / 2
  let C := T + 1 + T * CR ^ 2 * (2 * Cf)
  have hδ : 0 < δ := by norm_num [δ, eta]
  have hq : 0 < q := half_pos (lt_min hc hδ)
  obtain ⟨N₀, hC⟩ := lp_absorb C q hq
  refine ⟨q, hq, N₀, ?_⟩
  intro N hN₀ hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hdm : dm N = sc eb N := by
    apply min_eq_right
    apply Real.rpow_le_rpow_of_exponent_le hn
    norm_num [eb, eta]
  have hcut : likelihoodScale N * charge N * (dm N ^ 2)⁻¹ = (N : ℝ) ^ (-δ) := by
    rw [hdm]
    unfold likelihoodScale charge sc
    rw [← Real.rpow_mul_natCast hnp.le, ← Real.rpow_neg hnp.le, ← Real.rpow_neg_one,
      ← Real.rpow_add hnp, ← Real.rpow_add hnp]
    congr 1
    norm_num [eb, δ, eta]
  have hl : 0 ≤ likelihoodScale N := Real.rpow_nonneg hnp.le _
  have h₁ : (N : ℝ) ^ (-c) ≤ (N : ℝ) ^ (-(2 * q)) := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold q
    linarith [min_le_left c δ]
  have h₂ : (N : ℝ) ^ (-δ) ≤ (N : ℝ) ^ (-(2 * q)) := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold q
    linarith [min_le_right c δ]
  calc
    _ = ((T + 1) * (N : ℝ) ^ (-c) + (T * CR ^ 2 * (2 * Cf)) * (N : ℝ) ^ (-δ)) *
          likelihoodScale N := by rw [← hcut]; ring
    _ ≤ (C * (N : ℝ) ^ (-(2 * q))) * likelihoodScale N := by
      apply mul_le_mul_of_nonneg_right _ hl
      unfold C
      rw [add_mul (T + 1) (T * CR ^ 2 * (2 * Cf))]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ ≤ ((N : ℝ) ^ q * (N : ℝ) ^ (-(2 * q))) * likelihoodScale N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC N hN₀) (Real.rpow_nonneg hnp.le _)) hl
    _ = _ := by rw [← Real.rpow_add hnp, show q + -(2 * q) = -q by ring]

end ChaosF.Proofs
