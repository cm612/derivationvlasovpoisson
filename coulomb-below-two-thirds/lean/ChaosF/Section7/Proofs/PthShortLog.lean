module

public import ChaosF.Section7.Proofs.PthShortCenters
public import ChaosF.Section7.Proofs.PthShortDeletion
public import ChaosF.Section7.Proofs.PthShortConstants
public import ChaosF.Section6.Proofs.ProbeNearIdentity

@[expose] public section

namespace ChaosF.Proofs

open Filter

theorem pth_short_log (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    2 + logScale N^2 + Cf ≤ logScale N^3/8 ∧ 8 ≤ logScale N^3 := by
  have hLt : Tendsto (fun N : ℕ => logScale N) atTop atTop := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.tendsto_log_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_natCast_atTop_atTop)
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 (hLt.eventually (eventually_ge_atTop (32 + |Cf|)))
  refine ⟨N₀, fun N hN => ?_⟩
  have h : 32 + |Cf| ≤ logScale N := h₀ N hN
  have h₁ : 32 ≤ logScale N := by linarith [abs_nonneg Cf]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (logScale N))
  have h₃ : logScale N ≤ logScale N^2 := by nlinarith
  constructor <;> linarith [le_abs_self Cf]

theorem pth_short_radius {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hs : I.Scales) :
    scRf N ≤ I.h := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rcases hs with ⟨hh,_⟩|⟨hh,_⟩|⟨hh,_⟩ <;> rw [hh] <;>
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

end ChaosF.Proofs
