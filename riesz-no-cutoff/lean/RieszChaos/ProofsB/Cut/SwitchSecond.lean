module

public import RieszChaos.ProofsB.Cut.SwitchWeight
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- The switch sees the velocities only through their difference. -/
theorem cut_switch_second_velocity (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (i j : Phase) :
    fderiv ℝ (fun v : Pos => switchC χ row N i (j.1,v)) j.2 =
      -fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) j) i.2 := by
  let F := fun u : Pos => χ ((1 / 4 : ℝ) * switchMinimum row N (i.1 - j.1) u)
  let L : Pos ≃L[ℝ] Pos := ContinuousLinearEquiv.neg ℝ
  change fderiv ℝ (fun v : Pos => F (i.2 - v)) j.2 =
    -fderiv ℝ (fun v : Pos => F (v - j.2)) i.2
  rw [fderiv_comp_sub]
  change fderiv ℝ ((fun u : Pos => F (i.2 + u)) ∘ L) j.2 = _
  rw [L.comp_right_fderiv, fderiv_comp_add_left]
  ext v
  change fderiv ℝ F (i.2 - j.2) (-v) = -fderiv ℝ F (i.2 - j.2) v
  exact map_neg _ _

theorem cut_switch_second_weighted_mean {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Phase,
      (∫⁻ j in {j : Phase | ‖i.2 - j.2‖ ≤ 2 * (N : ℝ) ^ min η (1 / 20)},
        ENNReal.ofReal (‖fderiv ℝ (fun v : Pos => switchC χ row N i (j.1,v)) j.2‖ *
          ‖rieszKernel α (i.1 - j.1)‖) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (C * (1 + ‖i.2‖) * signB row N * (N : ℝ) ^ η) := by
  simpa only [cut_switch_second_velocity, norm_neg] using
    cut_switch_weighted_mean hf hα1 hα2 hχ row hrow hη

end RieszChaos.ProofsB
