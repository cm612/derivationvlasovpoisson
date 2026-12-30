module

public import RieszChaos.ProofsB.Cut.ForestVisitScale

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def cut_visit_coeff (r : ScalesRow) (c L A : ℝ≥0∞) : ℝ≥0∞ :=
  4 * (A * ((5400 * cut_forest_speed_cost r 2 c L)^2 * L))

theorem cut_visit_coeff_finite (r : ScalesRow) {c L A : ℝ≥0∞}
    (hc : c ≠ ⊤) (hl : L ≠ ⊤) (ha : A ≠ ⊤) :
    cut_visit_coeff r c L A ≠ ⊤ := by
  have h := cut_visit_speed_finite r c L hc hl
  unfold cut_visit_coeff
  finiteness

theorem cut_visit_uniform_budget (r : ScalesRow) {N : ℕ} (hn : 1 ≤ N)
    (c L A : ℝ≥0∞) {X R : ℝ} (hx : 1 ≤ X) (hr : 0 ≤ R) :
    4 * (A * ENNReal.ofReal X * ENNReal.ofReal R *
      ((ENNReal.ofReal (5400 * signM r N) * cut_forest_speed_cost r (2 * X) c L)^2 * L)) ≤
    cut_visit_coeff r c L A * ENNReal.ofReal (X^3 * (R * signM r N ^ 2)) := by
  have hm : 0 ≤ signM r N := by
    have := signm_pos r hn
    unfold signM
    positivity
  have hx' : 0 ≤ X := zero_le_one.trans hx
  refine le_trans (b := 4 * (A * ENNReal.ofReal X * ENNReal.ofReal R *
    ((ENNReal.ofReal (5400 * signM r N) * (cut_forest_speed_cost r 2 c L * ENNReal.ofReal X))^2 *
      L))) ?_ ?_
  · gcongr
    exact cut_visit_speed_scale r c L hx
  unfold cut_visit_coeff
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5400),
      ENNReal.ofReal_mul (by positivity : 0 ≤ X^3),ENNReal.ofReal_mul hr,
      ENNReal.ofReal_pow hx',ENNReal.ofReal_pow hm]
  norm_num
  <;> exact le_of_eq (by ring)

end RieszChaos.ProofsB
