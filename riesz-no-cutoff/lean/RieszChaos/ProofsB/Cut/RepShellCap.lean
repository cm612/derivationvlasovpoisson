module

public import RieszChaos.ProofsB.Cut.RepRowApply
public import RieszChaos.ProofsB.Cut.CutRepeatPredictedCap
public import RieszChaos.ProofsB.Sign.SignBasic
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped InnerProductSpace

/-- The active multiplier lies in the spatial annulus and above the
relative speed cutoff. -/
theorem cut_repeat_active_support {α T : ℝ} {f : ℝ → Phase → ℝ}
    {a : ℝ → Phase → Pos} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    (hrow : IsSignScaleRow row) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (u : ℝ) (Z : Config N) :
    let zi := predictedPath α χ row flow.Φ n s N i j i u Z
    let zj := predictedPath α χ row flow.Φ n s N i j j u Z
    let Y := position zi - position zj
    let W := velocity zi - velocity zj
    cutPredictedSymbol a χ row flow n s i j u Z ≠ 0 →
      signA row N ≤ ‖Y‖ ∧ ‖Y‖ ≤ 2 * signRstar row N ∧ signW row N ≤ ‖W‖ := by
  intro zi zj Y W hne
  have hA := signA_pos row hN
  have hR := signRstar_pos row hN
  have hW := signW_pos row hN
  have hscale := signA_le_signRstar hrow hN
  have hforce (he : predictionForce α χ row N Y = 0) : False := by
    apply hne
    change ⟪_, predictionForce α χ row N Y⟫_ℝ * _ = _
    rw [he, inner_zero_right, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have ha := hχ.eq_one _ (div_nonneg (norm_nonneg Y) hA.le) ((div_le_iff₀ hA).2 (by simpa using h.le))
    have hr := hχ.eq_one _ (div_nonneg (norm_nonneg Y) hR.le) ((div_le_iff₀ hR).2 (by simpa using h.le.trans hscale))
    exact hforce (by simp [predictionForce, ha, hr])
  · by_contra! h
    have ha := hχ.eq_zero _ ((le_div_iff₀ hA).2 (by linarith))
    have hr := hχ.eq_zero _ ((le_div_iff₀ hR).2 h.le)
    exact hforce (by simp [predictionForce, ha, hr])
  · by_contra! h
    have hw := hχ.eq_one _ (div_nonneg (norm_nonneg W) hW.le) ((div_le_iff₀ hW).2 (by simpa using h.le))
    apply hne
    change _ * (1 - χ (‖W‖ / signW row N)) = _
    rw [hw, sub_self, mul_zero]

/-- An active prediction has a shell occupation bound throughout the full
window. The constant depends only on the symbol's Lipschitz bound. -/
theorem cut_repeat_active_shell_cap {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      ∀ (a : ℝ → Phase → Pos) (C r : ℝ), 0 ≤ C → 0 < r → r ≤ signRstar row N →
      let h := signH row N
      let Y := fun u => position (predictedPath α χ row flow.Φ n s N i j i u Z) -
        position (predictedPath α χ row flow.Φ n s N i j j u Z)
      (∀ u ∈ Ioc 0 h, ∀ z z', ‖a (s + u) z - a (s + u) z'‖ ≤ C * phaseDist z z') →
      (∫ u in (0 : ℝ)..h, if r ≤ ‖Y u‖ ∧ ‖Y u‖ ≤ 2 * r then
          |cutPredictedSymbol a χ row flow n s i j u Z| else 0) ≤
        24 * C * r ^ (-1 + (row.d : ℝ)) := by
  filter_upwards [cut_repeat_predicted_direction_row hα hf hframe hχ hrow hd,
    cut_repeat_row_scales row hrow 0, eventually_ge_atTop (1 : ℕ)] with N H hscl hN
  intro s hs n hn i j Z hij hgood a C r hC hr hrR h Y ha
  by_cases hvis : ∃ u ∈ Ioc 0 h, cutPredictedSymbol a χ row flow n s i j u Z ≠ 0
  · obtain ⟨u, hu, hne⟩ := hvis
    have hsupp := cut_repeat_active_support (a := a) hχ hrow flow n s hN i j u Z hne
    obtain ⟨U, hU, e, he, hprog, hvel⟩ :=
      H s hs n hn i j Z hij hgood u (Ioc_subset_Icc_self hu) hsupp.2.1 hsupp.2.2
    have hU0 : 0 < U := by linarith [signW_pos row hN]
    have hrU : 2 * r ≤ 3 * U := by linarith [hscl.2.2.2]
    refine cut_repeat_predicted_cap_conditional (a := a) hα.pos hχ row hN hd flow n s i j Z
      hr (hrR.trans (S11.signRstar_le_one hrow hN)) hC hU0 hrU e he hprog ?_ ha
    exact fun v hv _ _ => hvel v (Ioc_subset_Icc_self hv)
  · push Not at hvis
    rw [intervalIntegral.integral_of_le (signH_pos row hN).le]
    have hzero : (∫ u in Ioc 0 h, if r ≤ ‖Y u‖ ∧ ‖Y u‖ ≤ 2 * r then
        |cutPredictedSymbol a χ row flow n s i j u Z| else 0) = 0 := by
      calc
        _ = ∫ _u in Ioc 0 h, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu => by simp [hvis u hu]
        _ = 0 := by simp
    rw [hzero]
    positivity

end RieszChaos.ProofsB
