module

public import ChaosF.Section7.Proofs.StgSrcM

/-! # Real-variable helpers for the chain `sts_chain` (StgSource): the class bound and the power bound. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical

set_option maxHeartbeats 800000 in
theorem sts_rhs_le (C4 Lg Λ Nr τ z h p q Y K : ℝ) (hC4 : 0 ≤ C4) (hLg : 0 < Lg) (hΛ : 0 ≤ Λ)
    (hz : 0 < z) (hh : 0 < h) (hp : 0 < p) (hN : 0 ≤ Nr) (hτ : 0 ≤ τ) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hY0 : 0 ≤ Y) (hYmax : Y ≤ 8 * Λ * Lg * τ * Real.sqrt (h / p)) :
    C4 * (32 * Λ / Lg ^ 4) ^ 2 * Lg ^ 16 * (Nr * τ ^ 4 * z * h) +
      C4 * (K + 1) * (p * (q / z) + 4 * (p * (Nr * τ ^ 2 * Y ^ 2 * z))) ≤
    C4 * (1024 * Λ ^ 2 * Lg ^ 8 * (Nr * τ ^ 4 * z * h) +
      (K + 1) * (p * (q / z) + 256 * Λ ^ 2 * Lg ^ 2 * (Nr * τ ^ 4 * z * h))) := by
  have hYsq : Y ^ 2 ≤ (8 * Λ * Lg * τ) ^ 2 * (h / p) := by
    have h1 : Y ^ 2 ≤ (8 * Λ * Lg * τ * Real.sqrt (h / p)) ^ 2 := pow_le_pow_left₀ hY0 hYmax 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hh.le hp.le)] at h1
    exact h1
  have hkey : p * Y ^ 2 ≤ (8 * Λ * Lg * τ) ^ 2 * h := by
    have h2 := mul_le_mul_of_nonneg_right hYsq hp.le
    calc p * Y ^ 2 = Y ^ 2 * p := by ring
      _ ≤ (8 * Λ * Lg * τ) ^ 2 * (h / p) * p := h2
      _ = (8 * Λ * Lg * τ) ^ 2 * h := by field_simp
  have hA : 0 ≤ Nr * τ ^ 2 * z := mul_nonneg (mul_nonneg hN (sq_nonneg _)) hz.le
  have hkey2 : p * (Nr * τ ^ 2 * Y ^ 2 * z) ≤ 64 * Λ ^ 2 * Lg ^ 2 * (Nr * τ ^ 4 * z * h) := by
    calc p * (Nr * τ ^ 2 * Y ^ 2 * z) = (Nr * τ ^ 2 * z) * (p * Y ^ 2) := by ring
      _ ≤ (Nr * τ ^ 2 * z) * ((8 * Λ * Lg * τ) ^ 2 * h) := mul_le_mul_of_nonneg_left hkey hA
      _ = 64 * Λ ^ 2 * Lg ^ 2 * (Nr * τ ^ 4 * z * h) := by ring
  have hc2 : C4 * (32 * Λ / Lg ^ 4) ^ 2 * Lg ^ 16 = C4 * (1024 * Λ ^ 2 * Lg ^ 8) := by
    field_simp
    ring
  have hC : 0 ≤ C4 * (K + 1) := mul_nonneg hC4 (by linarith)
  have e1 : C4 * (K + 1) * (p * (q / z) + 4 * (p * (Nr * τ ^ 2 * Y ^ 2 * z))) ≤
      C4 * (K + 1) * (p * (q / z) + 256 * Λ ^ 2 * Lg ^ 2 * (Nr * τ ^ 4 * z * h)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have hR : C4 * (1024 * Λ ^ 2 * Lg ^ 8 * (Nr * τ ^ 4 * z * h) +
      (K + 1) * (p * (q / z) + 256 * Λ ^ 2 * Lg ^ 2 * (Nr * τ ^ 4 * z * h))) =
      C4 * (1024 * Λ ^ 2 * Lg ^ 8) * (Nr * τ ^ 4 * z * h) +
      C4 * (K + 1) * (p * (q / z) + 256 * Λ ^ 2 * Lg ^ 2 * (Nr * τ ^ 4 * z * h)) := by ring
  rw [hc2, hR]
  linarith [e1]


theorem sts_pow_le (x K L : ℝ) (k n : ℕ) (hx : |x| ≤ K) (hL : 1 ≤ L) (hkn : k ≤ n) (hK : 0 ≤ K) :
    |x * L ^ k| ≤ K * L ^ n := by
  have hL0 : 0 ≤ L := by linarith
  rw [abs_mul, abs_of_nonneg (pow_nonneg hL0 k)]
  calc |x| * L ^ k ≤ K * L ^ k := mul_le_mul_of_nonneg_right hx (pow_nonneg hL0 k)
    _ ≤ K * L ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hkn) hK

end ChaosF.Proofs
