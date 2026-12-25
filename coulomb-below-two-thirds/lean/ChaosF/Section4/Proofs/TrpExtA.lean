module
public import ChaosF.Section4.Proofs.MissPath

/-! # `triple_sum_test`: the radius `d♭` in the exterior test (helper prefix `trp_`)

Facts about `Step.dFlat N = N^{-378559 η}` used by `trp_ext` (the copy of `price_exterior_tests`
with `I.d` replaced by `Step.dFlat N`). -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- `d♭ = N^{-378559 η}`. -/
theorem trp_dflat_eq {N : ℕ} (hN : 0 < N) : Step.dFlat N = (N : ℝ) ^ (-(378559 * eta)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  unfold Step.dFlat scd powScale
  rw [← Real.rpow_add hn]
  congr 1
  push_cast
  ring

/-- The exponents of the exterior test at the radius `d♭`. -/
theorem trp_dflat_exponents : ExteriorExponents (100315 * eta) (378559 * eta) (260880 * eta) := by
  constructor <;> norm_num [eta]

/-- The core radius is below `d♭/16` for large `N`. -/
theorem trp_core_flat : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ β, BetaRange β →
    coreRadius β N ≤ Step.dFlat N / 16 := by
  obtain ⟨N₀, hN₀⟩ := cap_small_power (0.321441:ℝ) (1/16:ℝ) (by norm_num) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN hN2 β hβ
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hβ' : coreRadius β N ≤ (N:ℝ)^(-0.7:ℝ) := by
    unfold coreRadius
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hβ.1])
  rw [trp_dflat_eq (by omega : 0 < N)]
  refine hβ'.trans ?_
  have hc : (N:ℝ)^(-0.321441:ℝ) ≤ 1/16 := hN₀ N hN
  calc
    (N:ℝ)^(-0.7:ℝ) = (N:ℝ)^(-0.321441:ℝ) * (N:ℝ)^(-(378559 * eta)) := by
      rw [← Real.rpow_add hn]; congr 1; norm_num [eta]
    _ ≤ (1/16:ℝ) * (N:ℝ)^(-(378559 * eta)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
