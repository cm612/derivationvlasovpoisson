module

public import RieszChaos.ProofsB.Cut.ForestSpeed

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_visit_speed_scale (r : ScalesRow) (c L : ℝ≥0∞) {X : ℝ} (hx : 1 ≤ X) :
    cut_forest_speed_cost r (2 * X) c L ≤ cut_forest_speed_cost r 2 c L * ENNReal.ofReal X := by
  unfold cut_forest_speed_cost
  dsimp only
  rw [add_mul _ _ (ENNReal.ofReal X)]
  refine add_le_add ?_ ?_
  · exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr hx)
  rw [mul_right_comm _ L,← ENNReal.ofReal_mul (by positivity),mul_right_comm (1 + (2:ℝ))]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (show 1 + 2 * X ≤ (1+2)*X by linarith) (sq_nonneg _))) le_rfl

theorem cut_visit_speed_finite (r : ScalesRow) (c L : ℝ≥0∞) (hc : c ≠ ⊤) (hl : L ≠ ⊤) :
    cut_forest_speed_cost r 2 c L ≠ ⊤ := by
  unfold cut_forest_speed_cost
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl⟩

noncomputable def cut_visit_power (r : ScalesRow) : ℝ :=
  (r.Rstar : ℝ) * (1 + (r.d : ℝ)) + 2 * ((r.m : ℝ) + 2 * (r.b : ℝ))

theorem cut_visit_power_eq (r : ScalesRow) {N : ℕ} (hn : 1 ≤ N) :
    (N:ℝ)^(-cut_visit_power r) = signRstar r N ^ (1 + (r.d:ℝ)) * signM r N ^ 2 := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  unfold cut_visit_power signM signRstar signm signB lengthScale
  rw [← Real.rpow_mul hN.le,← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN,
    ← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN]
  congr 1
  push_cast
  ring

end RieszChaos.ProofsB
