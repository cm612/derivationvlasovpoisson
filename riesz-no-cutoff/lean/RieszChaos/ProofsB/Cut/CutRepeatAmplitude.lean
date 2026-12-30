module

public import RieszChaos.ProofsB.Cut.CutDefs
public import RieszChaos.ProofsB.Sign.SignBasic

@[expose] public section

namespace RieszChaos.ProofsB

open scoped InnerProductSpace

/-- The force size on a shell with inner radius `r`. -/
theorem cut_repeat_force_le {α : ℝ} (hα : 0 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (hd : (row.d : ℝ) ≤ 2 - α)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {Y : Pos} (hY : r ≤ ‖Y‖) :
    ‖predictionForce α χ row N Y‖ ≤ r ^ (-2 + (row.d : ℝ)) := by
  have hY0 := hr.trans_le hY
  have hcoefA := smoothCutoff_nonneg_le_one hχ
    (div_nonneg (norm_nonneg Y) (signA_pos row hN).le)
  have hcoefR := smoothCutoff_nonneg_le_one hχ
    (div_nonneg (norm_nonneg Y) (signRstar_pos row hN).le)
  have hcoef : |χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hcoefA.2, hcoefR.1], by linarith [hcoefA.1, hcoefR.2]⟩
  unfold predictionForce
  rw [norm_smul, Real.norm_eq_abs, norm_rieszKernel α (norm_pos_iff.mp hY0)]
  calc
    _ ≤ ‖Y‖ ^ (-α) := mul_le_of_le_one_left (Real.rpow_nonneg hY0.le _) hcoef
    _ ≤ r ^ (-α) := Real.rpow_le_rpow_of_nonpos hr hY (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)

/-- The symbol difference supplies the relative-speed factor when both the
relative position and the velocity are bounded by the reference speed. -/
theorem cut_repeat_amplitude {α T : ℝ} {f : ℝ → Phase → ℝ}
    {a : ℝ → Phase → Pos} (hα : 0 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (hd : (row.d : ℝ) ≤ 2 - α)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (i j : Fin N)
    (u : ℝ) (Z : Config N) {r U C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C) :
    let zi := predictedPath α χ row flow.Φ n s N i j i u Z
    let zj := predictedPath α χ row flow.Φ n s N i j j u Z
    let Y := position zi - position zj
    let W := velocity zi - velocity zj
    r ≤ ‖Y‖ → ‖Y‖ ≤ U → ‖W‖ ≤ U →
    (∀ z z', ‖a (s + u) z - a (s + u) z'‖ ≤ C * phaseDist z z') →
    |cutPredictedSymbol a χ row flow n s i j u Z| ≤
      (2 * C * r ^ (-2 + (row.d : ℝ))) * U := by
  intro zi zj Y W hYr hYU hWU ha
  have hsum : phaseDist zi zj ≤ ‖Y‖ + ‖W‖ := by
    change Real.sqrt (‖Y‖ ^ 2 + ‖W‖ ^ 2) ≤ ‖Y‖ + ‖W‖
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg Y) (norm_nonneg W)]⟩
  have hψ : ‖a (s + u) zi - a (s + u) zj‖ ≤ 2 * C * U :=
    (ha zi zj).trans (by
      have h := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hYU hWU)) hC
      linarith)
  have hc := smoothCutoff_nonneg_le_one hχ (div_nonneg (norm_nonneg W) (signW_pos row hN).le)
  have hg : |1 - χ (‖W‖ / signW row N)| ≤ 1 := abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩
  change |⟪a (s + u) zi - a (s + u) zj, predictionForce α χ row N Y⟫_ℝ *
      (1 - χ (‖W‖ / signW row N))| ≤ _
  rw [abs_mul]
  calc
    _ ≤ |⟪a (s + u) zi - a (s + u) zj, predictionForce α χ row N Y⟫_ℝ| :=
      mul_le_of_le_one_right (abs_nonneg _) hg
    _ ≤ ‖a (s + u) zi - a (s + u) zj‖ * ‖predictionForce α χ row N Y‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (2 * C * U) * r ^ (-2 + (row.d : ℝ)) :=
      mul_le_mul hψ (cut_repeat_force_le hα hχ row hN hd hr hr1 hYr)
        (norm_nonneg _) ((norm_nonneg _).trans hψ)
    _ = _ := by ring

end RieszChaos.ProofsB
