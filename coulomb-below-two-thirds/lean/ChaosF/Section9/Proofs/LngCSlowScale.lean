module

public import ChaosF.Section9.Proofs.LngCCapSmall

/-! # Scale comparisons for the slow shells -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9

lemma lngC_slow_scale (Cf pad : ℝ) (hp : 0 < pad) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → 2 ≤ logScale N →
      (3 : ℝ) ≤ N ∧ |Cf| + 1 ≤ (N : ℝ)^2 ∧
      2 * sc xT N < pad ∧ 2 * sc xT N ≤ 1 ∧
      ∀ U : ℝ, sc xr N / 4 ≤ U →
        Cf * (2*sc xT N) ≤ U/16 ∧ 2*sc xf N ≤ U/16 ∧ sc xT N ≤ U := by
  obtain ⟨N₀, hN₀⟩ := lngC_cap_small (2 * Cf) pad hp
  refine ⟨N₀, ?_⟩
  intro N hN₀' _ hlog
  obtain ⟨hN, hCf, hpad, htime, hfield, hsmall⟩ := hN₀ N hN₀'
  have hcast : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hT : 0 ≤ sc xT N := Real.rpow_nonneg hcast _
  have hf : 0 ≤ sc xf N := Real.rpow_nonneg hcast _
  have hCf₂ : |2 * Cf| = 2 * |Cf| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hCf₂] at hCf hfield
  refine ⟨hN, by linarith only [hCf, abs_nonneg Cf], hpad, htime, ?_⟩
  intro U hU
  have hprod : (2 * |Cf| + 1) * (2 * sc xT N) ≤ U / 8 := by
    linarith only [hfield, hU]
  have hCf' : 2 * Cf ≤ 2 * |Cf| + 1 := by linarith only [le_abs_self Cf]
  have hCf'' := mul_le_mul_of_nonneg_right hCf' (mul_nonneg zero_le_two hT)
  have hT' := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) ≤ 2 * |Cf| + 1 by linarith only [abs_nonneg Cf]) (mul_nonneg zero_le_two hT)
  have hf' : 2 * (2 * sc xf N) ≤ 16 * (100 * logScale N) * (2 * sc xf N) :=
    mul_le_mul_of_nonneg_right (by linarith only [hlog]) (mul_nonneg zero_le_two hf)
  have hU₀ : 0 ≤ U := (div_nonneg (show 0 ≤ sc xr N from Real.rpow_nonneg hcast _) (by norm_num)).trans hU
  exact ⟨by linarith only [hCf'', hprod],
    by linarith only [hf', hsmall, hU, hU₀], by linarith only [hT', hprod, hU₀]⟩

end ChaosF.Proofs
