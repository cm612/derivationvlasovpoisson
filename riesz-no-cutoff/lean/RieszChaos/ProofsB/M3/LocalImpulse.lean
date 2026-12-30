module

public import RieszChaos.ProofsB.M3.LocalPrimitive
public import RieszChaos.ProofsB.Mid.MidActualAClamped

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped Interval

/-- The clamped annulus depends on the density only at the evaluation time. -/
theorem mthree_annulus_local {α T c B ν t : ℝ} {χ : ℝ → ℝ} {f g : ℝ → Phase → ℝ}
    (ht : t ∈ profileTimeInterval T) (he : f t = g t) :
    midAnnulusClamped α T χ c B ν f t = midAnnulusClamped α T χ c B ν g t := by
  unfold midAnnulusClamped midAnnulusMean
  rw [micClamp_of_mem ht, he]

/-- Causality of the actual N2 triangular impulse, including the final clamped window. -/
theorem mthree_impulse_local {α T c B ν s L : ℝ} {χ : ℝ → ℝ} {f g : ℝ → Phase → ℝ}
    {Φ Ψ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T g Ψ)
    (hs : s ∈ profileTimeInterval T) (hL : 0 ≤ L)
    (he : EqOn f g (Icc s (s+L))) :
    midAClamped α T χ c B ν L f Φ s = midAClamped α T χ c B ν L g Ψ s := by
  funext x y
  unfold midAClamped
  rw [micClamp_of_mem hs]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hL] at hu
  have ht := mthree_clamp_between hs hu.1
  have hmem := micClamp_mem hf.hT (s+u)
  have hsub : Icc s (micClamp T (s+u)) ⊆ Icc s (s+L) :=
    Icc_subset_Icc le_rfl (ht.2.trans (add_le_add_right hu.2 s))
  have eq := mthree_frame_local hf hΦ hΨ hs.1 ht.1 hmem.2 (he.mono hsub)
  dsimp only
  rw [eq, mthree_annulus_local hmem (he (hsub (right_mem_Icc.mpr ht.1)))]

end RieszChaos.ProofsB
