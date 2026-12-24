module
public import RepulsiveChaos.Restart.Shell.Base

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter

/-- (GG0) `shellVisit` is symmetric in its two marks. -/
theorem shellVisit_symm (δ : ℝ) (N : ℕ) (late : Bool) (r ball : ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (z z' : Phase) :
    shellVisit δ N late r ball φ t z z' = shellVisit δ N late r ball φ t z' z := by
  unfold shellVisit
  congr 2
  refine setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
  have h1 : ‖relRefPos φ t u z z'‖ = ‖relRefPos φ t u z' z‖ := by
    simp only [relRefPos]; exact norm_sub_rev _ _
  have h2 : ‖relRefVel φ t u z z'‖ = ‖relRefVel φ t u z' z‖ := by
    simp only [relRefVel]; exact norm_sub_rev _ _
  rw [h1, h2]

end RepulsiveChaos
