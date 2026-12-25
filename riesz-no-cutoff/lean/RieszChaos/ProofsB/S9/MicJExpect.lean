module

public import RieszChaos.ProofsB.S9.MicJDefs
public import RieszChaos.ProofsB.S2.S2StatementsProved
public import RieszChaos.ProofsB.S3.GoodBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# S9: the first estimate of `eq:J`

`predictionJExpectation_le` proves `E_k J^l_{ik} ≲_* h² / N` from the
deterministic comparison `J ≤ 65 C H` and the integrated S2 conditional-mean
estimate, using the pair-Fubini bound of S3 (`integral_predictionHPair_le`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Conditional expectation of `J^l` over the second mark, at fixed initial
phase `z` of the first mark. -/
noncomputable def predictionJExpectation (f : ℝ → Phase → ℝ) (C : ℝ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z : Phase) : ℝ :=
  ∫ z' : Phase, predictionJAt C row N lval Φ s z z' ∂(vlasovMeasure f s)

/-- Pointwise non-negativity of the integrand of `J^l` on `[0,h]`. -/
lemma predictionJBracket_nonneg {row : ScalesRow} {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase) {u : ℝ}
    (hu0 : 0 ≤ u) (huH : u ≤ signH row N) :
    0 ≤ predictionJBracket row N lval Φ s z₁ z₂ u := by
  unfold predictionJBracket
  have hMnn : 0 ≤ predictionM row N lval
      (position (independentRel Φ s u z₁ z₂))
      (velocity (independentRel Φ s u z₁ z₂)) := by
    have := predictionM_ge_one row hN hl
      (position (independentRel Φ s u z₁ z₂))
      (velocity (independentRel Φ s u z₁ z₂))
    linarith
  have hYnn : 0 ≤ u * predictionM row N lval
      (position (independentRel Φ s u z₁ z₂))
      (velocity (independentRel Φ s u z₁ z₂)) :=
    mul_nonneg hu0 hMnn
  have hρpos := predictionRho_pos row N lval
    (velocity (independentRel Φ s u z₁ z₂)) (predictionTheta_pos row hN hl)
  have hBpos := predictionRadius_pos row hN hl
    (velocity (independentRel Φ s u z₁ z₂))
  have hdenpos : 0 < predictionRho row N lval
        (velocity (independentRel Φ s u z₁ z₂)) *
      predictionRadius row N lval
        (velocity (independentRel Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ)) := by
    have hpow : 0 < predictionRadius row N lval
        (velocity (independentRel Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ)) :=
      Real.rpow_pos_of_pos hBpos _
    positivity
  have hnum : 0 ≤ (if ‖position (independentRel Φ s u z₁ z₂)‖ ≤
      3 * predictionRadius row N lval
        (velocity (independentRel Φ s u z₁ z₂))
      then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  exact add_nonneg hYnn (div_nonneg hnum hdenpos.le)

/-- Joint measurability of the bracket in `(u, z₂)` at fixed `z₁`. -/
lemma measurable_predictionJBracket_snd (flow : IndependentVlasovFlow α T f)
    (s : ℝ) {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (z₁ : Phase) :
    Measurable (fun p : ℝ × Phase =>
      predictionJBracket row N lval flow.Φ s z₁ p.2 p.1) := by
  have hmap1 : Measurable (fun p : ℝ × Phase => ((s + p.1, s), z₁)) :=
    (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_const)
  have hmap2 : Measurable (fun p : ℝ × Phase => ((s + p.1, s), p.2)) :=
    (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_snd)
  have hψ1 : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s z₁) :=
    flow.measurable.comp hmap1
  have hψ2 : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s p.2) :=
    flow.measurable.comp hmap2
  have hrel : Measurable (fun p : ℝ × Phase => independentRel flow.Φ s p.1 z₁ p.2) := by
    have hsub : Measurable (fun p : ℝ × Phase =>
        flow.Φ (s + p.1) s z₁ - flow.Φ (s + p.1) s p.2) := hψ1.sub hψ2
    exact hsub
  have hY : Measurable (fun p : ℝ × Phase =>
      position (independentRel flow.Φ s p.1 z₁ p.2)) := measurable_fst.comp hrel
  have hW : Measurable (fun p : ℝ × Phase =>
      velocity (independentRel flow.Φ s p.1 z₁ p.2)) := measurable_snd.comp hrel
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB : Measurable (fun p : ℝ × Phase =>
      predictionRadius row N lval (velocity (independentRel flow.Φ s p.1 z₁ p.2))) :=
    (contDiff_predictionRadius row N lval hθ).continuous.measurable.comp hW
  have hρ : Measurable (fun p : ℝ × Phase =>
      predictionRho row N lval (velocity (independentRel flow.Φ s p.1 z₁ p.2))) :=
    (contDiff_predictionRho row N lval hθ).continuous.measurable.comp hW
  have hM : Measurable (fun p : ℝ × Phase =>
      predictionM row N lval
        (position (independentRel flow.Φ s p.1 z₁ p.2))
        (velocity (independentRel flow.Φ s p.1 z₁ p.2))) := by
    have hpair : Measurable (fun p : ℝ × Phase =>
        (position (independentRel flow.Φ s p.1 z₁ p.2),
         velocity (independentRel flow.Φ s p.1 z₁ p.2))) := hY.prodMk hW
    exact (measurable_predictionM row N lval).comp hpair
  have h3B : Measurable (fun p : ℝ × Phase =>
      (3 : ℝ) * predictionRadius row N lval
        (velocity (independentRel flow.Φ s p.1 z₁ p.2))) :=
    measurable_const.mul hB
  have hset : MeasurableSet {p : ℝ × Phase |
      ‖position (independentRel flow.Φ s p.1 z₁ p.2)‖ ≤
        3 * predictionRadius row N lval
          (velocity (independentRel flow.Φ s p.1 z₁ p.2))} :=
    measurableSet_le hY.norm h3B
  have hind : Measurable (fun p : ℝ × Phase =>
      (if ‖position (independentRel flow.Φ s p.1 z₁ p.2)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 z₁ p.2))
        then (1 : ℝ) else 0)) :=
    Measurable.ite hset measurable_const measurable_const
  have hpow : Measurable (fun p : ℝ × Phase =>
      predictionRadius row N lval
        (velocity (independentRel flow.Φ s p.1 z₁ p.2)) ^ (2 - (row.d : ℝ))) :=
    hB.pow_const _
  have hden : Measurable (fun p : ℝ × Phase =>
      predictionRho row N lval
          (velocity (independentRel flow.Φ s p.1 z₁ p.2)) *
        predictionRadius row N lval
          (velocity (independentRel flow.Φ s p.1 z₁ p.2)) ^ (2 - (row.d : ℝ))) :=
    hρ.mul hpow
  have hterm : Measurable (fun p : ℝ × Phase =>
      (if ‖position (independentRel flow.Φ s p.1 z₁ p.2)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 z₁ p.2))
        then (1 : ℝ) else 0) /
        (predictionRho row N lval
            (velocity (independentRel flow.Φ s p.1 z₁ p.2)) *
          predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 z₁ p.2)) ^ (2 - (row.d : ℝ)))) :=
    hind.div hden
  exact (measurable_fst.mul hM).add hterm

/-- Non-negativity of a pair entry of `J^l` when `C ≥ 0`. -/
lemma predictionJAt_nonneg (C : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase)
    (hC : 0 ≤ C) (hN : 1 ≤ N) (hl : 0 < lval) :
    0 ≤ predictionJAt C row N lval Φ s z₁ z₂ := by
  unfold predictionJAt
  refine mul_nonneg (div_nonneg hC (by positivity)) ?_
  refine intervalIntegral.integral_nonneg (signH_pos' row hN).le ?_
  intro u hu
  exact predictionJBracket_nonneg hN hl Φ s z₁ z₂ hu.1 hu.2

/-- Non-negativity of the matrix `J^l` when `C ≥ 0`. -/
lemma predictionJ_nonneg (C : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N)
    (hC : 0 ≤ C) (hN : 1 ≤ N) (hl : 0 < lval) :
    0 ≤ predictionJ C row N lval Φ s i k Z := by
  unfold predictionJ
  by_cases hik : i = k
  · rw [if_pos hik]
  · rw [if_neg hik]
    exact predictionJAt_nonneg C row N lval Φ s (Z i) (Z k) hC hN hl

/-- Joint measurability in `(u, z₂)` of `predictionM` at fixed `z₁`. -/
lemma measurable_predictionM_snd (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ) (z₁ : Phase) :
    Measurable (fun p : ℝ × Phase =>
      predictionM row N lval
        (position (independentRel flow.Φ s p.1 z₁ p.2))
        (velocity (independentRel flow.Φ s p.1 z₁ p.2))) := by
  have hmap1 : Measurable (fun p : ℝ × Phase => ((s + p.1, s), z₁)) :=
    (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_const)
  have hmap2 : Measurable (fun p : ℝ × Phase => ((s + p.1, s), p.2)) :=
    (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_snd)
  have hψ1 : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s z₁) :=
    flow.measurable.comp hmap1
  have hψ2 : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s p.2) :=
    flow.measurable.comp hmap2
  have hrel : Measurable (fun p : ℝ × Phase => independentRel flow.Φ s p.1 z₁ p.2) := by
    have hsub : Measurable (fun p : ℝ × Phase =>
        flow.Φ (s + p.1) s z₁ - flow.Φ (s + p.1) s p.2) := hψ1.sub hψ2
    exact hsub
  have hpair : Measurable (fun p : ℝ × Phase =>
      (position (independentRel flow.Φ s p.1 z₁ p.2),
       velocity (independentRel flow.Φ s p.1 z₁ p.2))) :=
    (measurable_fst.comp hrel).prodMk (measurable_snd.comp hrel)
  exact (measurable_predictionM row N lval).comp hpair

/-- Measurability in the second phase of `J^l`. -/
lemma measurable_predictionJAt_snd (flow : IndependentVlasovFlow α T f)
    (C : ℝ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (lval : ℝ) (hl : 0 < lval)
    (s : ℝ) (z₁ : Phase) :
    Measurable (fun z₂ : Phase => predictionJAt C row N lval flow.Φ s z₁ z₂) := by
  have hjoint := measurable_predictionJBracket_snd (flow := flow) (s := s)
    (row := row) (N := N) hN hl z₁
  have hint := measurable_intervalIntegral_zero
    (f := fun (u : ℝ) (z₂ : Phase) =>
      predictionJBracket row N lval flow.Φ s z₁ z₂ u) hjoint
  have hmap : Measurable (fun z₂ : Phase => (signH row N, z₂)) := by
    have hc : Measurable (fun _ : Phase => signH row N) := measurable_const
    exact hc.prodMk measurable_id
  have hcomp := hint.comp hmap
  have hmul := hcomp.const_mul (C / (N : ℝ))
  exact hmul

/-- A simple uniform bound on `H^l_{zz'} = predictionHPair`. -/
lemma predictionHPair_le_Mbar (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    predictionHPair row N lval Φ s z z' ≤
      (signH row N / (N : ℝ)) * (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  let Mbar : ℝ := 1 + lval ^ (-3 + (row.d : ℝ))
  have hMbar_nn : 0 ≤ Mbar := by
    have := Real.rpow_nonneg hl.le (-3 + (row.d : ℝ))
    positivity
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) (signH row N),
      ‖predictionM row N lval
        (position (independentRel Φ s u z z'))
        (velocity (independentRel Φ s u z z'))‖ ≤ Mbar := by
    intro u _
    rw [Real.norm_eq_abs,
      abs_of_nonneg (predictionM_nonneg row hN hl _ _)]
    exact predictionM_le row hrow hN hl hlh _ _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u : ℝ => predictionM row N lval
      (position (independentRel Φ s u z z'))
      (velocity (independentRel Φ s u z z')))
    (a := (0 : ℝ)) (b := signH row N) (C := Mbar) hbound
  have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..(signH row N),
      predictionM row N lval
        (position (independentRel Φ s u z z'))
        (velocity (independentRel Φ s u z z')) :=
    intervalIntegral.integral_nonneg hh0 (fun u _ => predictionM_nonneg row hN hl _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hnorm
  have hsub : |signH row N - 0| = signH row N := by
    rw [sub_zero, abs_of_nonneg hh0]
  rw [hsub] at hnorm
  unfold predictionHPair
  simpa [Mbar, mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hnorm (div_nonneg hh0 (by positivity))

/-- **First estimate of `eq:J` (TeX 1589):** `E_k J^l_{ik} ≲_* h² / N`. -/
theorem predictionJExpectation_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {C : ℝ} (hC : 0 ≤ C) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
        predictionJExpectation f C row N lval flow.Φ s z ≤
          K * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ) := by
  intro η hη
  obtain ⟨Cη, hCη0, hCηev⟩ :=
    s2_conditional_M_proved (f := f) hbase (chi := standardCutoff) standardCutoff_smooth
      hrow hα hd2 η hη
  refine ⟨65 * C * Cη, by positivity, ?_⟩
  filter_upwards [hCηev, eventually_ge_atTop 1] with N hCηN hN
  intro lval hlval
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
