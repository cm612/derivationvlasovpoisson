module

public import RieszChaos.ProofsB.Cut.RepGoodTrunc
public import RieszChaos.ProofsB.Cut.RepTailLaw

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

/-- The ordinary-score E1 estimate from the good spatial chart. Both the
large-mark restriction and the one-row good-event restriction are removed. -/
theorem cut_repeat_ordinary_from_chart {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) {n : ℕ} (hn : 0 < n)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hchart : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ i j : Fin N, i ≠ j →
      ∀ u ∈ Ioc 0 (signH row N),
        ((productLaw f s N).restrict
          {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}).map
            (fun Z => position (predictedPath α χ row flow.Φ n s N i j i u Z) -
              position (predictedPath α χ row flow.Φ n s N i j j u Z)) ≤
          ENNReal.ofReal Q • (volume : Measure Pos)) :
    ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T,
      ∀ i j : Fin N, i ≠ j →
      let P := fun Z => ∫ u in (0 : ℝ)..signH row N,
        |cutPredictedSymbol (velocityScore f) χ row flow n s i j u Z|
      Integrable (fun Z => P Z ^ 2) (productLaw f s N) ∧
        (∫ Z, P Z ^ 2 ∂productLaw f s N) ≤
          C * (N : ℝ) ^ η * (signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := by
  apply cut_repeat_score_uniform_conditional hα hrow hd hf hframe hχ n
  intro η hη
  obtain ⟨C, hC, hcut⟩ := cut_repeat_good_trunc hα hf hframe hχ hrow hd hn hQ hchart hη
  obtain ⟨B, hB, hcap⟩ := cut_repeat_score_envelope_uniform hα hf hχ hrow flow
  let e := (row.a : ℝ) * α
  let c := (row.h : ℝ) + (row.Rstar : ℝ) * (2 * (row.d : ℝ))
  let D := 2 * e + c
  refine ⟨C + B ^ 2, by positivity, ?_⟩
  filter_upwards [hcut, cut_repeat_mark_tail_eventually hf hframe
    (η := η / 3) (by positivity) D, eventually_ge_atTop (1 : ℕ)] with N hcut ht hN
  intro s hs i j hij
  let G := {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}
  let E := {Z : Config N | ∀ k : Fin N, japaneseBracket (Z k) < (N : ℝ) ^ (η / 3)}
  let μ := productLaw f s N
  let P := fun Z => ∫ u in (0 : ℝ)..signH row N,
    |cutPredictedSymbol (velocityScore f) χ row flow n s i j u Z|
  let M := signH row N * signRstar row N ^ (2 * (row.d : ℝ))
  let R := (N : ℝ)
  have hE : MeasurableSet E := by
    have hj : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq
      fun_prop
    have heq : E = ⋂ k : Fin N, {Z : Config N | japaneseBracket (Z k) < (N : ℝ) ^ (η / 3)} := by
      ext Z
      simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun k : Fin N => measurableSet_lt (hj.measurable.comp
      (measurable_pi_apply k)) measurable_const
  let _ := hf.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
  let _ : IsFiniteMeasure μ := by dsimp [μ]; rw [productLaw_eq_pi]; infer_instance
  have hm : Measurable P := cut_repeat_score_meas hf hχ hrow flow n hs hN i j
  have hbound (Z : Config N) : |P Z| ≤ B * R ^ e := hcap n N hN s hs i j Z
  have hi : Integrable (fun Z => P Z ^ 2) μ := by
    refine (integrable_const ((B * R ^ e) ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun Z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (P Z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound Z) 2
  have hEeq : Eᶜ = {Z : Config N | ∃ k : Fin N, R ^ (η / 3) ≤ japaneseBracket (Z k)} := by
    ext Z
    simp [E, R, not_lt]
  have ht' : (μ.restrict G).real Eᶜ ≤ R ^ (-D) := calc
    _ ≤ μ.real Eᶜ := by
      exact ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_le_self _)
    _ ≤ _ := by rw [hEeq]; exact ht s hs
  have hb := cut_repeat_add_mark_tail (μ.restrict G) hE hi.restrict
    (ae_of_all _ hbound) ht' (hcut s hs i j hij)
  have hR1 : 1 ≤ R := by dsimp [R]; exact_mod_cast hN
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hM : M = R ^ (-c) := by
    dsimp [M, c, R, signH, signRstar, lengthScale]
    rw [show -((row.h : ℝ) + (row.Rstar : ℝ) * (2 * (row.d : ℝ))) =
      -(row.h : ℝ) + (-(row.Rstar : ℝ)) * (2 * (row.d : ℝ)) by ring,
      Real.rpow_add hR0, Real.rpow_mul hR0.le]
  have htM : R ^ (-D) * (B * R ^ e) ^ 2 = B ^ 2 * M := by
    rw [hM, mul_pow, pow_two (R ^ e), ← Real.rpow_add hR0 e e, mul_left_comm,
      ← Real.rpow_add hR0]
    congr 2
    dsimp [D]
    ring
  change (∫ Z, P Z ^ 2 ∂μ.restrict G) ≤ (C + B ^ 2) * R ^ η * M
  refine hb.trans ?_
  rw [htM]
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hpow := Real.one_le_rpow hR1 hη.le
  calc
    _ ≤ C * R ^ η * M + B ^ 2 * R ^ η * M :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg B) hpow) hM0)
    _ = _ := by ring

end RieszChaos.ProofsB
