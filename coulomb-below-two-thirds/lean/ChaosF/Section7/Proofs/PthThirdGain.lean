module

public import ChaosF.Section7.Proofs.PthInnerGain

/-! # Absorbing the dense omitted-source losses into the restart tolerance -/

@[expose] public section

namespace ChaosF.Proofs

open S7

theorem pth_third_tiny {N : ℕ} (hN : 2 ≤ N) (L : Restart N) (hh : 0 ≤ L.I.h) :
    tiny L (1 / 100) ≤ tiny L (1 / 10000) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold tiny
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hh)

theorem pth_third_gain (Cl C₁ : ℝ) (ml m₂ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ L : Restart N, 0 ≤ L.I.h → 0 ≤ C₁ →
      8000 * logScale N ^ 3 * (C₁ * logScale N ^ m₂) * (Cl * logScale N ^ ml) ^ 2 *
        powScale (-500) N * (likelihoodScale N * L.I.h) + tiny L (1 / 100) ≤
        tiny L (1 / 10000) := by
  obtain ⟨N₁, h₁⟩ := pth_inner_absorb (2 * 8000 * C₁ * Cl ^ 2) (3 + m₂ + ml * 2)
    (c := 1 / 2000) (by norm_num)
  obtain ⟨N₂, h₂⟩ := pth_inner_absorb 2 0 (c := 1 / 100) (by norm_num)
  refine ⟨N₁ + N₂, ?_⟩
  intro N hN₀ hN L hh _
  have hmain := h₁ N (by omega) hN L hh (1 / 10000) (by norm_num)
  have htail := h₂ N (by omega) hN L hh (1 / 10000) (by norm_num)
  have hscale : tiny L (1 / 2000) = powScale (-500) N * (likelihoodScale N * L.I.h) := by
    norm_num [tiny, powScale, eta]
  rw [hscale, pow_add, pow_add, pow_mul] at hmain
  simp only [pow_zero, mul_one] at htail
  rw [mul_pow]
  linarith only [hmain, htail]

end ChaosF.Proofs
