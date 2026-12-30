module

public import RieszChaos.ProofsB.SoftReverse.SfcMain
public import RieszChaos.ProofsB.SoftReverse.SofMain
public import RieszChaos.ProofsB.SoftReverse.RvsEndMain

/-! # `theorem_soft` from the dynamics input

The process limits (`sof_process_limit`) and the uniform total-variation formula (`rvs_soft_tv`) hold, so the soft
theorem follows from `SfcDynamics`: on one short time interval, every regularised profile family and every regularised
particle flow satisfies the forward and the reversed input. -/

@[expose] public section

namespace RieszChaos.ProofsB

open RieszChaos

/-- The process-limit half holds. -/
theorem sfc_process_holds : SfcProcessStmt := by
  intro σ T0 χ B f fd h T hT hTT0 S hS hin M hM L
  exact sof_process_limit h T hT hTT0 S hS hin M hM L

/-- The total-variation half holds. -/
theorem sfc_tv_holds : SfcTVStmt := by
  intro σ T β fin fd S hσ0 hσ hT hT1 hβ hc hP hF hin
  obtain ⟨c, hc0, hc⟩ := hc
  exact rvs_soft_tv hσ0 hσ hT hT1 hβ hc0 hc hP hF hin

/-- **`theorem_soft` from `SfcDynamics` alone** (same statement as `theorem_soft`). -/
theorem sfc_theorem_soft_of_dynamics (hdyn : SfcDynamics) :
    ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds),
      0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
        ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
          ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
            (h : SoftSetup σ T0 χ B f fd),
            SoftTheoremConclusion h T :=
  sfc_theorem_soft sfc_process_holds sfc_tv_holds hdyn

end RieszChaos.ProofsB
