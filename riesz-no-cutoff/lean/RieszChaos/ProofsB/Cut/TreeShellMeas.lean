module

public import RieszChaos.ProofsB.Cut.TreeShellPointwise

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- Shell restriction preserves the joint measurability required when
integrating offsets before configuration variables. -/
theorem cut_tree_shell_raw_meas (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (r : ℝ) (hN : 1 ≤ N) :
    Measurable (Function.uncurry (cut_tree_shell_raw D n N s i j r)) := by
  have hraw := cut_triple_raw_measurable D n N s hN
    (cut_triple_symbol_continuous D N hN).measurable i j
  have hm : Measurable (fun p : ℝ × Config N => (p.1,(s,p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hz (a : Fin N) := (cut_meas_predictedPath (α := D.α) D.hχ D.row D.flow.measurable n N i j a).comp hm
  have hY : Measurable (fun p : ℝ × Config N => ‖cut_tree_position D n N s i j p.1 p.2‖) :=
    ((measurable_fst.comp (hz i)).sub (measurable_fst.comp (hz j))).norm
  exact (hraw.comp measurable_swap).abs.ite
    ((measurableSet_le measurable_const hY).inter (measurableSet_le hY measurable_const)) measurable_const

theorem cut_tree_shell_impulse_meas (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (r : ℝ) (hN : 1 ≤ N) :
    Measurable (fun Z => ∫ u in (0:ℝ)..signH D.row N, cut_tree_shell_raw D n N s i j r u Z) := by
  simp_rw [intervalIntegral.integral_of_le (signH_pos D.row hN).le]
  exact ((cut_tree_shell_raw_meas D n N s i j r hN).stronglyMeasurable.integral_prod_left').measurable

end RieszChaos.ProofsB
