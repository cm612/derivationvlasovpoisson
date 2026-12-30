module

public import RieszChaos.ProofsB.Cut.TriActual

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped ENNReal InnerProductSpace

/-- The radial bound only requires a symbol-difference estimate at the
two predicted phases. It applies to polynomial symbols after mark
truncation. -/
theorem cut_tri_raw_local (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N)
    (u : ℝ) (Z : Config N) (hN : 1 ≤ N) (hR : 2 * signRstar D.row N ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) :
    let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
    let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
    ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ A →
    ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal A *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  intro zi zj ha
  let Y := cut_tree_position D n N s i j u Z
  let W := velocity zi - velocity zj
  let a := fun z => D.a N (flowClamp D.T (s + u)) z
  have hzero (hF : predictionForce D.α D.χ D.row N Y = 0) : cut_raw D n N s i j u Z = 0 := by
    unfold cut_raw cutPredictedSymbol
    change ⟪a zi - a zj, predictionForce D.α D.χ D.row N Y⟫_ℝ * _ = _
    rw [hF, inner_zero_right, zero_mul]
  by_cases hY : Y = 0
  · simp [hzero (by simp [hY, predictionForce, rieszKernel_zero])]
  by_cases hYball : Y ∈ Metric.ball (0 : Pos) (2 * signRstar D.row N)
  · have hy := ((show ‖Y‖ < 2 * signRstar D.row N by
          simpa only [Metric.mem_ball, dist_zero_right] using hYball).le.trans hR)
    have hF := cut_repeat_force_le D.hα.pos D.hχ D.row hN D.hd
      (norm_pos_iff.mpr hY) hy (le_refl ‖Y‖)
    have hχ := smoothCutoff_nonneg_le_one D.hχ
      (div_nonneg (norm_nonneg W) (signW_pos D.row hN).le)
    have hg : |1 - D.χ (‖W‖ / signW D.row N)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
    unfold cut_tree_radial
    rw [indicator_of_mem hYball, ← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    change |⟪a zi - a zj, predictionForce D.α D.χ D.row N Y⟫_ℝ *
      (1 - D.χ (‖W‖ / signW D.row N))| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul ha hF (norm_nonneg _) hA))
  · have hy : 2 * signRstar D.row N ≤ ‖Y‖ :=
      le_of_not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hYball)
    have hχR := D.hχ.eq_zero _ ((le_div_iff₀ (signRstar_pos D.row hN)).2 hy)
    have hχA := D.hχ.eq_zero _ ((le_div_iff₀ (signA_pos D.row hN)).2
      ((mul_le_mul_of_nonneg_left (signA_le_signRstar D.hrow hN) (by norm_num)).trans hy))
    simp [hzero (by simp [predictionForce, hχR, hχA])]

end RieszChaos.ProofsB
