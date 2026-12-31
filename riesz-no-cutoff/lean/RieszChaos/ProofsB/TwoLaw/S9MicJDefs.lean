module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S9.MicJDefs

/-! Version for two laws of
`RieszChaos.ProofsB.S9.MicJDefs`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma continuousOn_independentPath_s9_gen (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (z : Phase) :
    ContinuousOn (fun u : ℝ => Φ (s + u) s z) (Set.Icc (0 : ℝ) h) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have h0prof : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hc := hframe.characteristics.contDiffOn.continuousOn
  have hmapcont : ContinuousOn (fun u : ℝ => (s + u, Φ 0 s z)) (Set.Icc (0 : ℝ) h) :=
    ((continuous_const.add continuous_id).continuousOn).prodMk continuous_const.continuousOn
  have hmaps : Set.MapsTo (fun u : ℝ => (s + u, Φ 0 s z)) (Set.Icc (0 : ℝ) h)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
    intro u hu
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [hs.1, hu.1]
    · linarith [hs.2, hu.2, hh1]
  have hcomp := hc.comp hmapcont hmaps
  refine hcomp.congr ?_
  intro u hu
  have huprof : s + u ∈ profileTimeInterval T := by
    refine ⟨?_, ?_⟩
    · linarith [hs.1, hu.1]
    · linarith [hs.2, hu.2, hh1]
  exact (hframe.characteristics.composition (s + u) huprof 0 h0prof s hsprof z).symm

lemma continuousOn_predictionMAt_independent_gen (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {row : ScalesRow}
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hrow : IsSignScaleRow row) (z₁ z₂ : Phase) :
    ContinuousOn (fun u : ℝ =>
      predictionMAt row N lval Φ s u z₁ z₂) (Set.Icc (0 : ℝ) (signH row N)) := by
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  have hh1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  have hc1 : ContinuousOn (fun u : ℝ => Φ (s + u) s z₁)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_independentPath_s9_gen hframe hs hh0 hh1 z₁
  have hc2 : ContinuousOn (fun u : ℝ => Φ (s + u) s z₂)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_independentPath_s9_gen hframe hs hh0 hh1 z₂
  have hrel : ContinuousOn (fun u : ℝ => independentRel Φ s u z₁ z₂)
      (Set.Icc (0 : ℝ) (signH row N)) := hc1.sub hc2
  have hpair : ContinuousOn (fun u : ℝ =>
      (position (independentRel Φ s u z₁ z₂), velocity (independentRel Φ s u z₁ z₂)))
      (Set.Icc (0 : ℝ) (signH row N)) :=
    (continuous_fst.comp_continuousOn hrel).prodMk (continuous_snd.comp_continuousOn hrel)
  exact (continuous_predictionM row hN hl).comp_continuousOn hpair

lemma predictionJAt_le_predictionHAt_gen (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C) {lval : ℝ}
    (hlval : IsS2Radius row N lval)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) (z₁ z₂ : Phase) :
    predictionJAt C row N lval flow.Φ s z₁ z₂ ≤
      65 * C * predictionHAt row N lval flow.Φ s z₁ z₂ := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  have hh1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  unfold predictionJAt predictionHAt
  let Mfun : ℝ → ℝ := fun u =>
    predictionM row N lval
      (position (independentRel flow.Φ s u z₁ z₂))
      (velocity (independentRel flow.Φ s u z₁ z₂))
  have hMcont : ContinuousOn Mfun (Set.Icc (0 : ℝ) (signH row N)) := by
    simpa [Mfun, predictionMAt] using
      continuousOn_predictionMAt_independent_gen (hframe := hframe) (hs := hs)
        (row := row) hN hlpos hrow z₁ z₂
  have hM_int : IntervalIntegrable Mfun volume (0 : ℝ) (signH row N) :=
    ContinuousOn.intervalIntegrable_of_Icc hh0 hMcont
  have hg_meas : Measurable (fun u : ℝ =>
      predictionJBracket row N lval flow.Φ s z₁ z₂ u) :=
    measurable_predictionJBracket_u (flow := flow) s hN hlpos z₁ z₂
  have hg_int : IntervalIntegrable
      (fun u : ℝ => predictionJBracket row N lval flow.Φ s z₁ z₂ u)
      volume (0 : ℝ) (signH row N) := by
    refine IntervalIntegrable.mono_fun' (hM_int.const_mul (65 * signH row N))
      (hg_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    have hae : ∀ᵐ u ∂(volume.restrict (Set.uIoc 0 (signH row N))),
        u ∈ Set.Icc (0 : ℝ) (signH row N) := by
      rw [uIoc_of_le hh0]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact ⟨le_of_lt hu.1, hu.2⟩
    filter_upwards [hae] with u hu
    have hnn : 0 ≤ predictionJBracket row N lval flow.Φ s z₁ z₂ u := by
      unfold predictionJBracket
      have hMnn : 0 ≤ predictionM row N lval
          (position (independentRel flow.Φ s u z₁ z₂))
          (velocity (independentRel flow.Φ s u z₁ z₂)) := by
        have := predictionM_ge_one row hN hlpos
          (position (independentRel flow.Φ s u z₁ z₂))
          (velocity (independentRel flow.Φ s u z₁ z₂))
        linarith
      have hYnn : 0 ≤ u * predictionM row N lval
          (position (independentRel flow.Φ s u z₁ z₂))
          (velocity (independentRel flow.Φ s u z₁ z₂)) :=
        mul_nonneg hu.1 hMnn
      have hdenpos : 0 < predictionRho row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂)) *
          predictionRadius row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ)) := by
        have hdrow : 0 ≤ (row.d : ℝ) ∧ (row.d : ℝ) < 1 := by
          rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
        have hρ := predictionRho_pos row N lval
          (velocity (independentRel flow.Φ s u z₁ z₂)) (predictionTheta_pos row hN hlpos)
        have hB := predictionRadius_pos row hN hlpos
          (velocity (independentRel flow.Φ s u z₁ z₂))
        have hpow : 0 < predictionRadius row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ)) :=
          Real.rpow_pos_of_pos hB _
        positivity
      have htermnn : 0 ≤ (if ‖position (independentRel flow.Φ s u z₁ z₂)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂))
          then (1 : ℝ) else 0) /
          (predictionRho row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂)) *
            predictionRadius row N lval
              (velocity (independentRel flow.Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ))) := by
        have hnum : 0 ≤ (if ‖position (independentRel flow.Φ s u z₁ z₂)‖ ≤
            3 * predictionRadius row N lval
              (velocity (independentRel flow.Φ s u z₁ z₂))
            then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        exact div_nonneg hnum hdenpos.le
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle := predictionJBracket_le hrow hN hlpos hlh
      (position (independentRel flow.Φ s u z₁ z₂))
      (velocity (independentRel flow.Φ s u z₁ z₂)) hu.1 hu.2
    simpa [predictionJBracket, Mfun] using hle
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionJBracket row N lval flow.Φ s z₁ z₂ u ≤
        65 * signH row N * Mfun u := by
    intro u hu
    exact predictionJBracket_le hrow hN hlpos hlh _ _ hu.1 hu.2
  have hint_le := intervalIntegral.integral_mono_on hh0 hg_int (hM_int.const_mul _) hpoint
  have hmul := mul_le_mul_of_nonneg_left hint_le (div_nonneg hC (by positivity : (0 : ℝ) ≤ N))
  calc (C / (N : ℝ)) *
        ∫ u in (0 : ℝ)..(signH row N),
          predictionJBracket row N lval flow.Φ s z₁ z₂ u
      ≤ (C / (N : ℝ)) *
          ∫ u in (0 : ℝ)..(signH row N), 65 * signH row N * Mfun u := hmul
    _ = 65 * C * ((signH row N / (N : ℝ)) *
          ∫ u in (0 : ℝ)..(signH row N), Mfun u) := by
        rw [intervalIntegral.integral_const_mul]
        ring
    _ = 65 * C * predictionHAt row N lval flow.Φ s z₁ z₂ := by
        simp [predictionHAt, predictionMAt, Mfun]

theorem predictionJ_le_predictionH_gen (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C) {lval : ℝ}
    (hlval : IsS2Radius row N lval)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) (i k : Fin N) (Z : Config N) :
    predictionJ C row N lval flow.Φ s i k Z ≤
      65 * C * predictionH row N lval flow.Φ s i k Z := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  unfold predictionJ
  by_cases hik : i = k
  · rw [if_pos hik]
    have hHnonneg := predictionH_nonneg_s9 (row := row) hN hlpos flow.Φ s i k Z
    exact le_trans (by norm_num : (0 : ℝ) ≤ 0) (mul_nonneg (mul_nonneg (by norm_num) hC) hHnonneg)
  · rw [if_neg hik]
    have hpair := predictionJAt_le_predictionHAt_gen flow hframe hrow hN hC hlval s hs (Z i) (Z k)
    simpa [predictionH, predictionMAt, predictionHAt] using hpair

end RieszChaos
