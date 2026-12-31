module

public import RieszChaos.ProofsB.Cut.ForestSpeed
public import RieszChaos.ProofsB.Cut.ForestSwitch

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The velocity-cost constant of a visit, at velocity cutoff `2x` with `x ≥ 1`. -/
theorem sgt4c_visit_cost (r : ScalesRow) (κ L : ℝ≥0∞) (hκ : κ ≠ ⊤) (hL : L ≠ ⊤) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ x : ℝ, 1 ≤ x → ∀ N : ℕ, 0 ≤ signM r N →
      ENNReal.ofReal (5400 * signM r N) * cut_forest_speed_cost r (2 * x) κ L ≤
        A * ENNReal.ofReal x * ENNReal.ofReal (signM r N) := by
  let p := predictionP r
  let C := 3 * volume.real (Metric.ball (0 : Pos) 1) *
    (1 / 3 + (Real.sqrt 2) ^ (2 * p) / (3 - 2 * p))
  refine ⟨ENNReal.ofReal 5400 * (κ * ENNReal.ofReal (2 * C) +
    ENNReal.ofReal (3 * ((2:ℝ) ^ p) ^ 2) * L), ?_, ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hκ ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL⟩)
  intro x hx N hs
  unfold cut_forest_speed_cost
  simp only
  have hxr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx
  have h1 : ENNReal.ofReal ((1 + 2 * x) * ((2:ℝ) ^ p) ^ 2) ≤
      ENNReal.ofReal (3 * ((2:ℝ) ^ p) ^ 2) * ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hx0 : 0 ≤ x := by linarith
    have hq : 0 ≤ ((2:ℝ) ^ p) ^ 2 := by positivity
    nlinarith [mul_nonneg hx0 hq]
  have hs' : ENNReal.ofReal (5400 * signM r N) =
      ENNReal.ofReal 5400 * ENNReal.ofReal (signM r N) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
  rw [hs']
  calc ENNReal.ofReal 5400 * ENNReal.ofReal (signM r N) *
        (κ * ENNReal.ofReal (2 * C) + ENNReal.ofReal ((1 + 2 * x) * ((2:ℝ) ^ p) ^ 2) * L)
      ≤ ENNReal.ofReal 5400 * ENNReal.ofReal (signM r N) *
        (κ * ENNReal.ofReal (2 * C) * ENNReal.ofReal x +
          ENNReal.ofReal (3 * ((2:ℝ) ^ p) ^ 2) * ENNReal.ofReal x * L) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply add_le_add
        · exact le_mul_of_one_le_right bot_le hxr
        · exact mul_le_mul_of_nonneg_right h1 bot_le
    _ = ENNReal.ofReal 5400 * (κ * ENNReal.ofReal (2 * C) +
          ENNReal.ofReal (3 * ((2:ℝ) ^ p) ^ 2) * L) * ENNReal.ofReal x *
          ENNReal.ofReal (signM r N) := by ring

end RieszChaos.ProofsB
