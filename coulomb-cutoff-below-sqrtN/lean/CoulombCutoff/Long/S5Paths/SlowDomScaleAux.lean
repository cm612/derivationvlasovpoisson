module

public import CoulombCutoff.Long.S5Paths.PartnerSpeedAux

@[expose] public section

namespace CoulombCutoff

/-- On every path scale the slow speed threshold exceeds the tracking scale by
the reserved logarithmic power. -/
theorem slowDom_slow_scale {β : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a J : ℝ} (hs : IsPathScale (rangeOf β) N T Δ U H a J) :
    lScale N ^ deltaPath * etaScale β N ≤ (rangeOf β).Sslow β N H U := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf
    split_ifs <;> simp
  obtain ⟨_, _, hh, _, _, hz, _, _⟩ := scale_exponents hr hN hs
  have hθ : 0 ≤ (rangeOf β).theta N H U := by
    unfold PathRange.theta
    rcases hr with h | h <;> rw [h] at hz ⊢ <;>
      norm_num [stdRange, extRange] at hz ⊢ <;> linarith
  rw [PathRange.Sslow, mul_comm (lScale N ^ deltaPath)]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : 0 ≤ etaScale β N := by unfold etaScale cutoffScale; positivity
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_lt_lScale hN).le (by linarith)) he

/-- A fixed multiple of the tracking scale is eventually below both speed margins. -/
theorem slowDom_speed_margins {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (D : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ T Δ U H a J : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a J →
        D * etaScale β N ≤ (rangeOf β).Sslow β N H U ∧
        D * etaScale β N ≤ (rangeOf β).Vcut N H U := by
  obtain ⟨N₁, h₁⟩ := lScale_rpow_eventually (e := deltaPath) (by norm_num [deltaPath]) D
  obtain ⟨N₂, h₂⟩ := partner_speed_eventually hβ D
  refine ⟨max 2 (max N₁ N₂), fun N hN T Δ U H a J hs => ⟨?_, h₂ N (by omega) T Δ U H a J hs⟩⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : 0 ≤ etaScale β N := by unfold etaScale cutoffScale; positivity
  exact (mul_le_mul_of_nonneg_right (h₁ N (by omega)) he).trans (slowDom_slow_scale (by omega) hs)

end CoulombCutoff
