module

public import RieszChaos.ProofsB.Cut.ForestMixed
public import RieszChaos.ProofsB.Cut.ForestVisitChart
public import RieszChaos.ProofsB.Cut.ForestVisitGood
public import RieszChaos.ProofsB.Cut.TrpSymm

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_forest_switch_symm (r : ScalesRow) (N : ℕ) (z w : Phase) :
    switchS r N z w = switchS r N w z := by
  have he (Y W : Pos) : switchMinimum r N (-Y) (-W) = switchMinimum r N Y W := by
    simp only [inner_neg_left,inner_neg_right,neg_neg,norm_neg,smul_neg,switchMinimum,switchMinimizer,switchQuadratic,predictionRadius,predictionRho,
      ← neg_add]
  unfold switchS
  rw [← neg_sub (position z),← neg_sub (velocity z),he]

noncomputable def cut_forest_actual (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (u : Option ℝ) (Z : Config N) : ℝ≥0∞ :=
  match u with
  | none => ENNReal.ofReal (switchS D.row N (Z i) (Z j))
  | some t => ENNReal.ofReal |cut_raw D n N s i j t Z|

theorem cut_forest_actual_meas (D : CutTrial) (n N : ℕ) (hn : 1 ≤ N) (s : ℝ)
    (i j : Fin N) (u : Option ℝ) : Measurable (cut_forest_actual D n N s i j u) := by
  cases u with
  | none =>
    have hm : Measurable (fun Z : Config N => (Z i,Z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact ((measurable_switchS D.row hn).comp hm).ennreal_ofReal
  | some t => exact (cut_visit_fixed_meas D n N hn s t i j).abs.ennreal_ofReal

theorem cut_forest_actual_symm (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (u : Option ℝ) (Z : Config N) :
    cut_forest_actual D n N s i j u Z = cut_forest_actual D n N s j i u Z := by
  cases u with
  | none => exact congrArg ENNReal.ofReal (cut_forest_switch_symm _ _ _ _)
  | some t =>
    simp only [cut_forest_actual,cut_triple_raw_symm D n N s i j t Z]

end RieszChaos.ProofsB
