module

public import RieszChaos.ProofsB.Cut.TrpSixComplete

@[expose] public section

namespace RieszChaos.ProofsB

open scoped BigOperators InnerProductSpace

theorem cut_triple_index_symm {N : ℕ} (i j : Fin N) :
    predictionIndexSet i j = predictionIndexSet j i := by
  ext k
  simp only [mem_predictionIndexSet, and_comm]

theorem cut_triple_background_symm (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N)
    (t : ℕ) (k : Fin N) (u : ℝ) (Z : Config N) :
    backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t k u Z =
    backgroundPath D.α D.χ D.row D.flow.Φ n s N j i t k u Z := by
  induction t generalizing k u with
  | zero => rfl
  | succ t ih =>
    simp only [backgroundPath, cut_triple_index_symm i j, ih,
      show (k = i ∨ k = j) = (k = j ∨ k = i) from propext or_comm]

theorem cut_triple_tested_symm (D : CutTrial) (n N : ℕ) (s : ℝ) (i j k : Fin N)
    (t : ℕ) (u : ℝ) (Z : Config N) :
    testedPath D.α D.χ D.row D.flow.Φ n s N i j k t u Z =
    testedPath D.α D.χ D.row D.flow.Φ n s N j i k t u Z := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    simp only [testedPath, cut_triple_index_symm i j, ih, cut_triple_background_symm D n N s i j]

theorem cut_triple_predicted_symm (D : CutTrial) (n N : ℕ) (s : ℝ) (i j k : Fin N)
    (u : ℝ) (Z : Config N) :
    predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z =
    predictedPath D.α D.χ D.row D.flow.Φ n s N j i k u Z := by
  by_cases hij : i = j
  · subst j; rfl
  by_cases hi : k = i
  · subst k
    simp [predictedPath, hij, Ne.symm hij, cut_triple_tested_symm D n N s i j]
  by_cases hj : k = j
  · subst k
    simp [predictedPath, hij, Ne.symm hij, cut_triple_tested_symm D n N s i j]
  · simp [predictedPath, hij, Ne.symm hij, hi, hj, cut_triple_background_symm D n N s i j]

theorem cut_triple_switch_symm (r : ScalesRow) (N : ℕ) (z w : Phase) :
    switchS r N z w = switchS r N w z := by
  have hY : position z - position w = -(position w - position z) := by abel
  have hW : velocity z - velocity w = -(velocity w - velocity z) := by abel
  unfold switchS
  rw [hY, hW]
  have hr (V : Pos) : predictionRadius r N (signB r N) (-V) =
      predictionRadius r N (signB r N) V := by
    simp [predictionRadius, predictionRho]
  have hm (Y V : Pos) : switchMinimizer r N (-Y) (-V) = switchMinimizer r N Y V := by
    simp [switchMinimizer, hr]
  simp only [switchMinimum, hm, switchQuadratic, hr, smul_neg, ← neg_add, norm_neg] <;> rfl

theorem cut_triple_raw_symm (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N)
    (u : ℝ) (Z : Config N) :
    cut_raw D n N s i j u Z = cut_raw D n N s j i u Z := by
  let P := fun k => predictedPath D.α D.χ D.row D.flow.Φ n s N j i k u Z
  let a := fun t => D.a N (flowClamp D.T t)
  simp only [cut_raw, cutPredictedSymbol, cut_triple_predicted_symm D n N s i j]
  change ⟪a (s+u) (P i) - a (s+u) (P j),
      predictionForce D.α D.χ D.row N (position (P i) - position (P j))⟫_ℝ *
      (1 - D.χ (‖velocity (P i) - velocity (P j)‖ / signW D.row N)) =
    ⟪a (s+u) (P j) - a (s+u) (P i),
      predictionForce D.α D.χ D.row N (position (P j) - position (P i))⟫_ℝ *
      (1 - D.χ (‖velocity (P j) - velocity (P i)‖ / signW D.row N))
  have hA : a (s+u) (P i) - a (s+u) (P j) = -(a (s+u) (P j) - a (s+u) (P i)) := by abel
  have hY : position (P i) - position (P j) = -(position (P j) - position (P i)) := by abel
  have hW : velocity (P i) - velocity (P j) = -(velocity (P j) - velocity (P i)) := by abel
  rw [hA, hY, hW]
  simp only [predictionForce, norm_neg, rieszKernel_neg, smul_neg, inner_neg_neg]

end RieszChaos.ProofsB
