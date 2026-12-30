module

public import RieszChaos.ProofsB.M3.LocalFlow
public import RieszChaos.ProofsB.ShlDefs

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped Interval

/-- For a forward integration step the clamped time stays in the same history. -/
theorem mthree_clamp_between {T s u : ℝ} (hs : s ∈ profileTimeInterval T)
    (hu : 0 ≤ u) : micClamp T (s+u) ∈ Icc s (s+u) :=
  ⟨le_max_of_le_right (le_min (le_add_of_nonneg_right hu) hs.2),
    max_le (add_nonneg hs.1 hu) (min_le_left _ _)⟩

/-- Causality of the triangular primitive for an arbitrary pair of input kernels. -/
theorem mthree_tri_local {α T s h : ℝ} {f g : ℝ → Phase → ℝ}
    {Φ Ψ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T g Ψ)
    (hs : s ∈ profileTimeInterval T) (hh : 0 ≤ h)
    (he : EqOn f g (Icc s (s+h))) {β γ : ℝ → Phase → Phase → ℝ}
    (hb : EqOn β γ (Icc s (s+h))) :
    micTriKernel T h β Φ s = micTriKernel T h γ Ψ s := by
  funext x y
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hh] at hu
  have ht := mthree_clamp_between hs hu.1
  have hsub : Icc s (micClamp T (s+u)) ⊆ Icc s (s+h) :=
    Icc_subset_Icc le_rfl (ht.2.trans (add_le_add_right hu.2 s))
  have eq := mthree_frame_local hf hΦ hΨ hs.1 ht.1 (micClamp_mem hf.hT (s+u)).2
    (he.mono hsub)
  dsimp only
  rw [eq, hb (hsub (right_mem_Icc.mpr ht.1))]

theorem mthree_shell_local {α r t : ℝ} {χ : ℝ → ℝ} {f g : ℝ → Phase → ℝ}
    (he : f t = g t) :
    shellSymmetrisedKernel α χ r f t = shellSymmetrisedKernel α χ r g t := by
  unfold shellSymmetrisedKernel bKernel shellLinearisedKernel velocityScore
    shellRieszField spatialDensity
  rw [he]

theorem mthree_primitive_local {α T s h r : ℝ} {χ : ℝ → ℝ} {f g : ℝ → Phase → ℝ}
    {Φ Ψ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T g Ψ)
    (hs : s ∈ profileTimeInterval T) (hh : 0 ≤ h)
    (he : EqOn f g (Icc s (s+h))) :
    shlP T h α χ r f Φ s = shlP T h α χ r g Ψ s :=
  mthree_tri_local hf hΦ hΨ hs hh he (fun _ ht => mthree_shell_local (he ht))

end RieszChaos.ProofsB
