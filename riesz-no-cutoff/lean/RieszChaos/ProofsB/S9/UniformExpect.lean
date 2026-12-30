module

public import RieszChaos.ProofsB.S10.R1.R1S9Uniform

/-!
# Uniform-in-time one-row S9 first `eq:J` expectation estimate

The fixed-time theorem `predictionJExpectation_le_uniform` has the time
parameter `s` outside the existential constant `K`, even though its proof
takes `K = 65 * C * Cη` from the time-uniform S2 theorem
`s2_conditional_M_proved`.  This module records the same proof with the
uniform quantifier order `∀ᶠ N, ∀ s ∈ [0,T], ...`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos

theorem predictionJExpectation_le_uniformS {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
        predictionJExpectation f C row N lval flow.Φ s z ≤
          K * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ) := by
  intro η hη
  obtain ⟨Cη, hCη0, hCηev⟩ :=
    s2_conditional_M_proved (f := f) hbase (chi := standardCutoff) standardCutoff_smooth
      hrow hα hd2 η hη
  refine ⟨65 * C * Cη, by positivity, ?_⟩
  filter_upwards [hCηev, eventually_ge_atTop 1] with N hCηN hN
  intro s hs lval hlval z
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hMbar_nn : 0 ≤ 1 + lval ^ (-3 + (row.d : ℝ)) := by
    have := Real.rpow_nonneg hlpos.le (-3 + (row.d : ℝ))
    positivity
  -- integrability of `H^l_{z·}`
  have hHmeas : Measurable (fun z' : Phase =>
      predictionHPair row N lval flow.Φ s z z') := by
    have hjoint := measurable_predictionM_snd (flow := flow) (s := s)
      (row := row) (N := N) (lval := lval) (z₁ := z)
    have hint := measurable_intervalIntegral_zero
      (f := fun (u : ℝ) (z' : Phase) =>
        predictionM row N lval
          (position (independentRel flow.Φ s u z z'))
          (velocity (independentRel flow.Φ s u z z'))) hjoint
    have hmap : Measurable (fun z' : Phase => (signH row N, z')) := by
      have hc : Measurable (fun _ : Phase => signH row N) := measurable_const
      exact hc.prodMk measurable_id
    have hcomp := hint.comp hmap
    have hmul := hcomp.const_mul (signH row N / (N : ℝ))
    simpa [predictionHPair] using hmul
  have hHbound : ∀ z' : Phase,
      ‖predictionHPair row N lval flow.Φ s z z'‖ ≤
        (signH row N / (N : ℝ)) *
          (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
    intro z'
    rw [Real.norm_eq_abs,
      abs_of_nonneg (predictionHPair_nonneg row hN hlpos flow.Φ s z z')]
    exact predictionHPair_le_Mbar row hrow hN hlpos hlh flow.Φ s z z'
  have hHint : Integrable (fun z' : Phase =>
      predictionHPair row N lval flow.Φ s z z') (vlasovMeasure f s) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable _ (Eventually.of_forall hHbound)
  -- pointwise domination of `J^l_{z·}`
  have hJle : ∀ z' : Phase,
      predictionJAt C row N lval flow.Φ s z z' ≤
        65 * C * predictionHPair row N lval flow.Φ s z z' := by
    intro z'
    have h := predictionJAt_le_predictionHAt flow hframe hrow hN hC hlval s hs z z'
    simpa [predictionHAt, predictionHPair] using h
  have hJnn : ∀ z' : Phase, 0 ≤ predictionJAt C row N lval flow.Φ s z z' := by
    intro z'
    unfold predictionJAt
    refine mul_nonneg (div_nonneg hC (by positivity)) ?_
    refine intervalIntegral.integral_nonneg (signH_pos' row hN).le ?_
    intro u hu
    exact predictionJBracket_nonneg hN hlpos flow.Φ s z z' hu.1 hu.2
  have hJmeas : Measurable (fun z' : Phase =>
      predictionJAt C row N lval flow.Φ s z z') :=
    measurable_predictionJAt_snd (flow := flow) C row hN lval hlpos s z
  have hJInt : Integrable (fun z' : Phase =>
      predictionJAt C row N lval flow.Φ s z z') (vlasovMeasure f s) := by
    refine Integrable.mono' (hHint.const_mul (65 * C)) hJmeas.aestronglyMeasurable ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (hJnn z')]
    exact hJle z'
  have hmono : predictionJExpectation f C row N lval flow.Φ s z ≤
      65 * C * ∫ z' : Phase,
        predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure f s) := by
    unfold predictionJExpectation
    calc ∫ z' : Phase, predictionJAt C row N lval flow.Φ s z z'
          ∂(vlasovMeasure f s)
        ≤ ∫ z' : Phase, 65 * C * predictionHPair row N lval flow.Φ s z z'
          ∂(vlasovMeasure f s) :=
          integral_mono hJInt (hHint.const_mul (65 * C)) hJle
      _ = 65 * C * ∫ z' : Phase,
            predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure f s) := by
          rw [integral_const_mul]
  have hMinput : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z' : Phase,
          predictionM row N lval (position (ξ - z')) (velocity (ξ - z'))
            ∂(vlasovMeasure f t)
        ≤ Cη * (N : ℝ) ^ η :=
    fun t ht ξ => hCηN lval hlval t ht ξ
  have hHbound_integral :=
    integral_predictionHPair_le hbase flow hframe hbase.hT row hrow hN
      hlpos hlh s hs hη.le hCη0 hMinput z
  calc predictionJExpectation f C row N lval flow.Φ s z
      ≤ 65 * C * ∫ z' : Phase,
          predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure f s) := hmono
    _ ≤ 65 * C * ((signH row N / (N : ℝ)) *
          (Cη * (N : ℝ) ^ η * signH row N)) :=
        mul_le_mul_of_nonneg_left hHbound_integral (by positivity)
    _ = 65 * C * Cη * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ) := by ring

end RieszChaos
