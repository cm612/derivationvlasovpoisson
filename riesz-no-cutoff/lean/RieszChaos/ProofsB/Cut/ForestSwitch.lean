module

public import RieszChaos.ProofsB.Cut.ForestSpeed

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

noncomputable def cut_forest_switch (r : ScalesRow) (N : ℕ) (V : ℝ) (u v y : Pos) : ℝ≥0∞ :=
  if ‖u-v‖ ≤ V then ENNReal.ofReal (switchS r N (0,u) (y,v)) else 0

theorem cut_forest_switch_eq (r : ScalesRow) (N : ℕ) {V : ℝ} (z w : Phase)
    (hv : ‖velocity z - velocity w‖ ≤ V) :
    cut_forest_switch r N V (velocity z) (velocity w) (position w - position z) =
      ENNReal.ofReal (switchS r N z w) := by
  rw [cut_forest_switch,ite_eq_left hv]
  simp [switchS,position,velocity]
  rfl

theorem cut_forest_switch_meas (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (V : ℝ) (u v : Pos) :
    Measurable (cut_forest_switch r N V u v) := by
  have hm : Measurable (fun y : Pos => ((0,u),(y,v)) : Pos → Phase × Phase) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  unfold cut_forest_switch
  by_cases h : ‖u-v‖ ≤ V
  · simp only [ite_eq_left h]
    exact ((measurable_switchS r hN).comp hm).ennreal_ofReal
  · simp only [ite_eq_right h]; exact measurable_const

theorem cut_forest_switch_integral {r : ScalesRow} (hr : IsSignScaleRow r)
    {N : ℕ} (hN : 1 ≤ N) (V : ℝ) (u v : Pos) :
    (∫⁻ y, cut_forest_switch r N V u v y) ≤
      ENNReal.ofReal (5400 * signM r N) * cut_forest_speed r N V (u-v) := by
  by_cases h : ‖u-v‖ ≤ V
  · simp only [cut_forest_switch,cut_forest_speed,ite_eq_left h]
    have hm : 0 ≤ 5400 * signM r N := by
      have := signm_pos r hN
      unfold signM
      positivity
    rw [← ENNReal.ofReal_mul hm, mul_comm (1 + ‖u-v‖),← mul_assoc]
    exact cut_tri_visit_slice hr hN (0,u) v
  · simp [cut_forest_switch,cut_forest_speed,h]

end RieszChaos.ProofsB
