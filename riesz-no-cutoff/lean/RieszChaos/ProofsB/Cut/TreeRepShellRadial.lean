module

public import RieszChaos.ProofsB.Cut.TreeShellRadial
public import RieszChaos.ProofsB.Cut.ForestMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_tree_rep_shell_radial (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (Z : Config N) (r u : ℝ) (hr : 0 < r) (A : ℝ≥0∞)
    (H : ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ A *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z)) :
    ENNReal.ofReal (cut_tree_shell_raw D n N s i j r u Z) ≤ A *
      cut_tree_radial (2*r) D.row.d (cut_tree_position D n N s i j u Z) := by
  let y := cut_tree_position D n N s i j u Z
  by_cases hS : r ≤ ‖y‖ ∧ ‖y‖ ≤ 2*r
  · rw [show cut_tree_shell_raw D n N s i j r u Z = |cut_raw D n N s i j u Z| from ite_eq_left hS]
    refine H.trans (mul_le_mul' le_rfl ?_)
    have hmem : y ∈ Metric.ball (0 : Pos) (2*(2*r)) := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith [hS.2]
    unfold cut_tree_radial
    rw [indicator_of_mem hmem]
    by_cases hb : y ∈ Metric.ball (0 : Pos) (2*signRstar D.row N)
    · rw [indicator_of_mem hb]
    · rw [indicator_of_notMem hb]
      exact zero_le
  · rw [show cut_tree_shell_raw D n N s i j r u Z = 0 from ite_eq_right hS, ENNReal.ofReal_zero]
    exact zero_le

end RieszChaos.ProofsB
