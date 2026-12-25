module

public import ChaosF.Section7.Proofs.PthCompareCard
public import ChaosF.Section7.Proofs.PthScales

@[expose] public section

namespace ChaosF.Proofs
open S6 S7

private theorem pth_large_log_budget (A c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → 48 * A * logScale N ≤ (N : ℝ) ^ (c / 2) := by
  obtain ⟨N₀, h⟩ := pth_log_small (48 * A) (c / 2) 1 (by positivity)
  refine ⟨N₀, fun N hN h₂ => ?_⟩
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr := Real.rpow_pos_of_pos hp (c / 2)
  have hh := (div_le_iff₀ hr).mp (h N hN)
  rw [pow_one] at hh
  linarith

/-- Summing the large-displacement budget over all shells costs at most half the decay exponent. -/
theorem pth_large_budget (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (F : Pred) (L : Restart N),
      BetaRange F.E.β → 0 < L.I.h →
      A * (∑ _z ∈ shells F.E N, 6 * tiny L c) ≤ tiny L (c / 2) := by
  obtain ⟨N₀, hlog⟩ := pth_large_log_budget A c hc
  refine ⟨N₀, fun N hN h₂ F L hβ hh => ?_⟩
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht : 0 ≤ tiny L c := by unfold tiny likelihoodScale; positivity
  have hcard := pth_compare_card F h₂ hβ
  calc
    _ = A * ((shells F.E N).card * (6 * tiny L c)) := by simp [nsmul_eq_mul]
    _ ≤ A * ((8 * logScale N) * (6 * tiny L c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hA
    _ = (48 * A * logScale N) * tiny L c := by ring
    _ ≤ (N : ℝ) ^ (c / 2) * tiny L c := mul_le_mul_of_nonneg_right (hlog N hN h₂) ht
    _ = tiny L (c / 2) := by
      rw [tiny, tiny, ← mul_assoc, ← Real.rpow_add hp]
      congr 2
      ring

end ChaosF.Proofs
