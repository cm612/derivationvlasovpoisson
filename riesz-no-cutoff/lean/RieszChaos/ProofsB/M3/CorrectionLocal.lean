module

public import RieszChaos.ProofsB.M3.Correction
public import RieszChaos.ProofsB.M3.LocalImpulse
public import RieszChaos.ProofsB.M3.History

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The shift and the pair primitive use parallel time intervals. -/
theorem mthree_correction_local {N N₀ : ℕ} {α T s : ℝ} {f g : ℝ → Phase → ℝ}
    {Φ Ψ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {sc : MidScales}
    (δ : ℝ) (hf : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T g Ψ)
    (hsc : N₀ ≤ N → MidPhysicalScales sc N) (hs : s ∈ profileTimeInterval T)
    (he : EqOn f g (Icc s (s + max (sc.h N) (sc.L N)))) :
    mthree_correction (N := N) N₀ δ α T f Φ χ sc s =
      mthree_correction (N := N) N₀ δ α T g Ψ χ sc s := by
  unfold mthree_correction mthree_guard
  by_cases hn : N₀ ≤ N
  · simp only [ite_eq_left hn]
    obtain ⟨_, hh, _, _, _, _, hL, _⟩ := hsc hn
    have hp := mthree_primitive_local (χ := χ) (r := sc.r N) hf hΦ hΨ hs hh.le
      (he.mono (Icc_subset_Icc le_rfl (add_le_add_right (le_max_left _ _) s)))
    have ha := mthree_impulse_local (χ := χ) (c := sc.c N) (B := sc.B N) (ν := sc.nu N)
      hf hΦ hΨ hs hL.le
      (he.mono (Icc_subset_Icc le_rfl (add_le_add_right (le_max_right _ _) s)))
    apply mthree_cutoff_congr
    · unfold midPhysicalP mshPClamp
      rw [micClamp_of_mem hs]
      unfold shlP at hp
      rw [hp]
    · funext X
      unfold midPhysicalZ midRawCorrection
      simp only [micClamp_of_mem hs, hp, ha]
  · simp only [ite_eq_right hn]

end RieszChaos.ProofsB
