module

public import ChaosF.Section7.Proofs.PthExcessCoef
public import ChaosF.Section7.Proofs.PthInnerGain

/-! # Absorbing the marker excess costs into the restart tolerance -/

@[expose] public section

namespace ChaosF.Proofs

open S7

theorem pth_excess_small (A C Cf Cl D C₁ : ℝ) (ml mD m₂ : ℕ)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hf : 0 ≤ Cf) (hd : 0 ≤ D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ L : Restart N, 0 < L.I.h →
      0 ≤ Cl * logScale N ^ ml → 0 ≤ C₁ * logScale N ^ m₂ →
      let Λ := C₁ * logScale N ^ m₂
      let G := pth_excess_coef N Cf (Cl * logScale N ^ ml) (D * logScale N ^ mD)
      2 * (A * (8 * logScale N) *
        (C * G * (10 * (Λ + Λ ^ 2) * (powScale (-2000) N * (likelihoodScale N * L.I.h))) +
          (3 * C) * (Λ * (2 * (powScale (-100) N * (likelihoodScale N * L.I.h)))))) ≤
        tiny L (1 / 30000) := by
  obtain ⟨B, _, m, hB⟩ := pth_excess_coef_bound Cf Cl D C₁ ml mD m₂ hf hd
  obtain ⟨N₁, h₁⟩ := pth_inner_absorb (320 * A * C * B) (m + 1) (c := 1 / 500) (by norm_num)
  obtain ⟨N₂, h₂⟩ := pth_inner_absorb (192 * A * C * C₁) (m₂ + 1) (c := 1 / 10000) (by norm_num)
  refine ⟨N₁ + N₂, ?_⟩
  intro N hN₀ hN L hh hl hΛ Λ G
  have hmain := h₁ N (by omega) hN L hh.le (1 / 30000) (by norm_num)
  have htail := h₂ N (by omega) hN L hh.le (1 / 30000) (by norm_num)
  have hpow₁ : tiny L (1 / 500) = powScale (-2000) N * (likelihoodScale N * L.I.h) := by
    norm_num [tiny, powScale, eta]
  have hpow₂ : tiny L (1 / 10000) = powScale (-100) N * (likelihoodScale N * L.I.h) := by
    norm_num [tiny, powScale, eta]
  have hg₀ : 0 ≤ tiny L (1 / 500) := by unfold tiny likelihoodScale; positivity
  have hlog : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have hg : G * (Λ + Λ ^ 2) ≤ B * logScale N ^ m := (hB N hN hl hΛ).2
  have hbound := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ 320 * A * C * logScale N * tiny L (1 / 500) by positivity)
  rw [pow_add, pow_one] at hmain htail
  rw [← hpow₁, ← hpow₂]
  dsimp only [Λ] at hbound ⊢
  linarith only [hmain, htail, hbound]

end ChaosF.Proofs
