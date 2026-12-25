module

public import ChaosF.Section6.Proofs.PairCapScales

/-! # The time window and cutoff scales for the probe estimates -/

@[expose] public section

namespace ChaosF.Proofs

open S6

theorem arr_probe_window (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      scTau N ≤ pad / 2 ∧ scRho N ≤ scRf N ∧ 0 < F.E.ε N := by
  by_cases hpad : 0 < pad
  · obtain ⟨N₁, h₁⟩ := cap_small_power (100194 * eta) (pad / 2) (by norm_num [eta]) (half_pos hpad)
    obtain ⟨N₂, h₂⟩ := cap_scales Cf
    refine ⟨N₁ + N₂, ?_⟩
    intro F N s hN h
    have hτ : scTau N ≤ pad / 2 := by
      simpa only [scTau, powScale, Int.cast_neg, Int.cast_ofNat, neg_mul] using h₁ N (by omega)
    have hsc := h₂ N (by omega) F.E.β h.env.beta
    exact ⟨hτ, hsc.2.2.2.2.2.2.1, hsc.1⟩
  · exact ⟨0, fun _ _ _ _ h => (hpad h.env.data.pad_pos).elim⟩

end ChaosF.Proofs
