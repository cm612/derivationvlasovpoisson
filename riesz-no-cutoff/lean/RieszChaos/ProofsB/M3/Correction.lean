module

public import RieszChaos.ProofsB.M3.JointCutoff
public import RieszChaos.ProofsB.M3.JointShift
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.Mid.MidRawCorrectionActualReg

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Keep the threshold fixed when comparing two input histories. -/
noncomputable def mthree_guard {N : ℕ} (N₀ : ℕ) (P : ConfigObservable N) :
    ConfigObservable N := if N₀ ≤ N then P else fun _ _ => 0

/-- The physical pair average and the translated triple, truncated at N9. -/
noncomputable def mthree_correction {N : ℕ} (N₀ : ℕ) (δ α T : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) : ConfigObservable N :=
  mthree_cutoff (midSourceB sc N) (midSourceT sc N) (midCutoffLam δ N)
    (mthree_guard N₀ (midPhysicalP α T f Φ χ sc))
    (mthree_guard N₀ (midPhysicalZ α T f Φ χ sc))

theorem mthree_correction_smooth {N N₀ : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {sc : MidScales}
    (δ : ℝ) (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hsc : N₀ ≤ N → MidPhysicalScales sc N) :
    ContDiffOn ℝ 1 (Function.uncurry (mthree_correction (N := N) N₀ δ α T f Φ χ sc))
      (profileTimeInterval T ×ˢ (univ : Set (Config N))) := by
  unfold mthree_correction mthree_guard
  by_cases hn : N₀ ≤ N
  · simp only [ite_eq_left hn]
    obtain ⟨hr, hh, _, hc, hcB, hν, hL, _⟩ := hsc hn
    apply mthree_cutoff_smooth
    · exact msh_mshPClamp_smooth hα hf hΦ hh (msh_shell_continuousOn hα hf hχ hr)
        (fun _ ht w => msh_shell_differentiableAt hα hf hχ hr ht w)
        (msh_shell_fderiv_continuousOn hα hf hχ hr)
    · apply mthree_joint_shift
      · apply (mid_primitive_joint_reg hα hf hΦ hχ hr hh).congr
        intro q hq
        rw [micClamp_of_mem hq.1]
      · exact mid_A_clamped_joint_reg hα hf hΦ hχ hc hcB hν hL
  · simp only [ite_eq_right hn]
    exact mthree_cutoff_smooth _ _ _ contDiffOn_const contDiffOn_const

end RieszChaos.ProofsB
