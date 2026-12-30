module

public import RieszChaos.ProofsB.SoftReverse.SdgRowA

/-! # Time-integrated symmetric kernel in the two forms used by the row induction

`∫_{z'} (∫_s^t sdyB)² ≤ c (t-s)(1+ℓ)` and `≤ c (t-s)²/d`, with `ℓ = log(1/d)` and `c` depending only on `C`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

set_option maxHeartbeats 800000 in
/-- Item (1) input: the two forms of the time-integrated symmetric kernel bound. -/
theorem sdg_beta_kappa (C : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∀ z : Phase,
      (∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0)
          ≤ c * (t - s) * (1 + Real.log (1 / d))) ∧
      (∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0)
          ≤ c * (t - s) ^ 2 / d) := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := sdg_beta C
  obtain ⟨C₂, hC₂0, hC₂⟩ := sdt_time2 C
  refine ⟨C₃ * (C₂ + 1), mul_nonneg hC₃0 (by linarith), fun d T χ g Φ hD s hs t ht hst z => ?_⟩
  have hb := hC₃ d T χ g Φ hD s hs t ht hst z
  obtain ⟨t2a, t2b⟩ := hC₂ d T χ g Φ hD s t hs.1 hst ht.2 z
  have hd : 0 < d := hD.d_pos
  have hd1 : d ≤ 1 := hD.d_le
  have hT : T ≤ 1 := by nlinarith [hD.T_pos, hD.C_one, hD.T_small]
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).2 hd1)
  have hh0 : 0 ≤ t - s := by linarith [hs.1, ht.2]
  have hh1 : t - s ≤ 1 := by linarith [hs.1, ht.2]
  have e1 : (t - s) ^ 2 ≤ (t - s) * (1 + Real.log (1 / d)) := by nlinarith
  have e2 : (t - s) ^ 2 ≤ (t - s) ^ 2 / d := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hd1 (sq_nonneg (t - s))]
  constructor
  · have key : (∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)) + (t - s) ^ 2
        ≤ (C₂ + 1) * ((t - s) * (1 + Real.log (1 / d))) := by
      have hsum : (C₂ + 1) * ((t - s) * (1 + Real.log (1 / d))) = C₂ * (t - s) * (1 + Real.log (1 / d)) + (t - s) * (1 + Real.log (1 / d)) := by ring
      linarith [t2a, e1, hsum]
    calc (∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0))
        ≤ C₃ * ((∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)) + (t - s) ^ 2) := hb
      _ ≤ C₃ * ((C₂ + 1) * ((t - s) * (1 + Real.log (1 / d)))) :=
          mul_le_mul_of_nonneg_left key hC₃0
      _ = C₃ * (C₂ + 1) * (t - s) * (1 + Real.log (1 / d)) := by ring
  · have key : (∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)) + (t - s) ^ 2
        ≤ (C₂ + 1) * ((t - s) ^ 2 / d) := by
      have hsum : (C₂ + 1) * ((t - s) ^ 2 / d) = C₂ * (t - s) ^ 2 / d + (t - s) ^ 2 / d := by ring
      linarith [t2b, e2, hsum]
    calc (∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0))
        ≤ C₃ * ((∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)) + (t - s) ^ 2) := hb
      _ ≤ C₃ * ((C₂ + 1) * ((t - s) ^ 2 / d)) :=
          mul_le_mul_of_nonneg_left key hC₃0
      _ = C₃ * (C₂ + 1) * (t - s) ^ 2 / d := by ring

end RieszChaos.ProofsB
