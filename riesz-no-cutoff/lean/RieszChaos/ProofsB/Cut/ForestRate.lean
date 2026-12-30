module

public import RieszChaos.ProofsB.Cut.ForestEstimate
public import RieszChaos.ProofsB.Cut.ForestVisitScale

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def cut_forest_rate (r : ScalesRow) (N : ℕ) (t : Option ℝ) : ℝ≥0∞ :=
  match t with
  | none => ENNReal.ofReal (signM r N)
  | some _ => ENNReal.ofReal (signRstar r N ^ (1 + (r.d:ℝ)))

noncomputable def cut_forest_radial_const (r : ScalesRow) : ℝ :=
  4 * Real.pi * (2:ℝ)^(1+(r.d:ℝ)) / (1+(r.d:ℝ))

theorem cut_forest_radial_mass (r : ScalesRow) (hr : IsSignScaleRow r)
    {N : ℕ} (hn : 1 ≤ N) {K : ℝ} (hk : 0 ≤ K) (X : ℝ) :
    (∫⁻ y, ENNReal.ofReal (K*X) * cut_tree_radial (signRstar r N) r.d y) =
    (ENNReal.ofReal K * ENNReal.ofReal (cut_forest_radial_const r)) * ENNReal.ofReal X *
      ENNReal.ofReal (signRstar r N ^ (1+(r.d:ℝ))) := by
  have hd := row_d_nonneg_of_isSignScaleRow hr
  have hj : 0 ≤ cut_forest_radial_const r := by unfold cut_forest_radial_const; positivity
  have hm : Measurable (cut_tree_radial (signRstar r N) r.d) :=
    (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  rw [lintegral_const_mul _ hm,cut_tree_radial_integral (signRstar_pos r hn) hd,ENNReal.ofReal_mul hk]
  unfold cut_forest_radial_const at hj ⊢
  rw [ENNReal.ofReal_mul hj]
  ac_rfl

theorem cut_forest_cost_le (r : ScalesRow) (hr : IsSignScaleRow r)
    {N : ℕ} (hn : 1 ≤ N) {K X : ℝ} (hk : 0 ≤ K) (hx : 1 ≤ X)
    (c L : ℝ≥0∞) (t : Option ℝ) :
    let A := 5400 * cut_forest_speed_cost r 2 c L +
      (ENNReal.ofReal K * ENNReal.ofReal (cut_forest_radial_const r)) * L
    cut_forest_cost r N (2*X) c L
      (∫⁻ y, ENNReal.ofReal (K*X) * cut_tree_radial (signRstar r N) r.d y) t ≤
      A * ENNReal.ofReal X * cut_forest_rate r N t := by
  intro A
  cases t with
  | none =>
    unfold cut_forest_cost cut_forest_rate
    simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5400)]
    refine (mul_le_mul' le_rfl (cut_visit_speed_scale r c L hx)).trans ?_
    refine le_trans ?_ (mul_le_mul' (mul_le_mul' (le_add_of_nonneg_right
      zero_le) le_rfl) le_rfl)
    norm_num
    exact le_of_eq (by ring)
  | some t =>
    simp only [cut_forest_cost,cut_forest_rate,cut_forest_radial_mass r hr hn hk]
    refine le_trans ?_ (mul_le_mul' (mul_le_mul' (le_add_of_nonneg_left
      zero_le) le_rfl) le_rfl)
    exact le_of_eq (by ring)

end RieszChaos.ProofsB
