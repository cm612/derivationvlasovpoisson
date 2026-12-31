module

public import RieszChaos.ProofsB.Cut.MixJetVisit
public import RieszChaos.ProofsB.M3.DriftZero

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

private theorem cut_mix_drift_indicator {μ : Measure Phase} [IsProbabilityMeasure μ]
    {E : Set Phase} (hE : MeasurableSet E) {a b m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm0 : 0 ≤ m) (hm : μ E ≤ ENNReal.ofReal m) :
    (∫⁻ y, ENNReal.ofReal (a * E.indicator (fun _ => (1 : ℝ)) y + b) ∂μ) ≤
      ENNReal.ofReal (a * m + b) := by
  have heq (y : Phase) : ENNReal.ofReal (a * E.indicator (fun _ => (1 : ℝ)) y + b) =
      E.indicator (fun _ => ENNReal.ofReal a) y + ENNReal.ofReal b := by
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one, ENNReal.ofReal_add ha hb]
    · simp [indicator_of_notMem hy]
  simp_rw [heq]
  rw [lintegral_add_right _ measurable_const, lintegral_indicator hE, setLIntegral_const,
    lintegral_const, measure_univ, mul_one]
  rw [ENNReal.ofReal_add (mul_nonneg ha hm0) hb, ENNReal.ofReal_mul ha]
  gcongr

/-- The two endpoint bounds use a single constant, uniform over the deficit. -/
theorem cut_mix_grad_zero_row (U : CutTrial)
    (hm : CutMixture U.α U.T U.g U.flow.Φ U.F)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval U.T, ∀ t ∈ profileTimeInterval U.T,
      MeasurePreserving (U.flow.Φ t s) (vlasovMeasure (U.F N) s) (vlasovMeasure (U.F N) t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N, 1 ≤ N → ∀ C, 0 ≤ C → ∀ d : ℝ, d ≤ 2 - U.α → ∀ r s : ℝ, 0 < r → r ≤ 1 →
      s ∈ Icc (0 : ℝ) U.T → ∀ x : Phase,
      (∫⁻ y, ENNReal.ofReal (varSupGradBound U.α C r U.flow.Φ s x y 0) ∂vlasovMeasure (U.F N) s) ≤
        ENNReal.ofReal (K*C * r ^ (1 + d)) ∧
      (∫⁻ y, ENNReal.ofReal (varSupGradBound U.α C r U.flow.Φ s x y 0 ^ 2) ∂vlasovMeasure (U.F N) s) ≤
        ENNReal.ofReal ((K*C) ^ 2 * r ^ (-1 + 2 * d)) := by
  obtain ⟨M, hM, hvisit⟩ := cut_mix_one_radius U hm hpush
  let K := 2 * (8 * M + 1)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro N hN C hC d hd r s hr hr1 hs x
  have hs' : s ∈ profileTimeInterval U.T := ⟨hs.1, by linarith [hs.2]⟩
  let μ := vlasovMeasure (U.F N) s
  let : IsProbabilityMeasure μ := U.prob N hN s hs'
  let E : Set Phase := {y | ‖position (U.flow.Φ s s x) - position (U.flow.Φ s s y)‖ ≤ 2 * r}
  have hm : MeasurableSet E := by
    have hc := flow_two_time_continuous U.frame hs' hs'
    exact (continuous_const.sub (continuous_fst.comp hc)).norm.measurable measurableSet_Iic
  have hE : μ E ≤ ENNReal.ofReal (M * (2 * r) ^ 3) := by
    simpa only [μ, E, norm_sub_rev (position (U.flow.Φ s s x))] using
      hvisit N hN s hs' s hs' (position (U.flow.Φ s s x)) (2 * r) (by positivity)
  let a := C * r ^ (-U.α)
  let b := a * r ^ (3 : ℕ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hr3 : r ^ (3 : ℕ) ≤ 1 := by simpa using pow_le_pow_left₀ hr.le hr1 3
  have hba : b ≤ a := mul_le_of_le_one_right ha hr3
  have hp (e : ℝ) : r * r ^ e = r ^ (1 + e) := by rw [Real.rpow_add hr, Real.rpow_one]
  have hform (y : Phase) : varSupGradBound U.α C r U.flow.Φ s x y 0 =
      a * E.indicator (fun _ => (1 : ℝ)) y + b := by
    unfold varSupGradBound
    rw [add_zero, add_zero, mul_add]
    change C * r * (r ^ (-1 - U.α) * E.indicator (fun _ => (1 : ℝ)) y) +
      C * r * r ^ (2 - U.α) = _
    have ha' : r * r ^ (-1 - U.α) = r ^ (-U.α) := by
      rw [hp, show 1 + (-1 - U.α) = -U.α by ring]
    have hb' : r * r ^ (2 - U.α) = r ^ (-U.α) * r ^ (3 : ℕ) := by
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_add hr]
      push_cast
      congr 1
      ring
    dsimp [a, b]
    rw [mul_assoc C r, ← mul_assoc r, ha', mul_assoc C r, hb']
    ring
  have hm0 : 0 ≤ M * (2 * r) ^ 3 := by positivity
  constructor
  · simp_rw [hform]
    refine (cut_mix_drift_indicator hm ha hb hm0 hE).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have he : a * (M * (2 * r) ^ 3) + b = C * (8 * M + 1) * r ^ (3 - U.α) := by
      have hpow : r ^ (-U.α) * r ^ (3 : ℕ) = r ^ (3 - U.α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr]
        push_cast
        congr 1
        ring
      dsimp [a, b]
      linear_combination (C * (8 * M + 1)) * hpow
    rw [he]
    have hpow := Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1 + d ≤ 3 - U.α by linarith)
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (by dsimp [K]; nlinarith [show 0 ≤ C * (8 * M + 1) * r ^ (1 + d) by positivity])
  · have hpoint (y : Phase) : varSupGradBound U.α C r U.flow.Φ s x y 0 ^ 2 ≤
        (2 * a) ^ 2 * E.indicator (fun _ => (1 : ℝ)) y + b ^ 2 := by
      rw [hform]
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy, mul_one, mul_one]
        exact (pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) 2).trans (le_add_of_nonneg_right (sq_nonneg b))
      · simp [indicator_of_notMem hy]
    refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpoint y)).trans ?_
    refine (cut_mix_drift_indicator hm (sq_nonneg _) (sq_nonneg _) hm0 hE).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hb2 : b ^ 2 ≤ a ^ 2 * r ^ (3 : ℕ) := by
      dsimp [b]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (pow_nonneg hr.le 3) (sub_nonneg.mpr hr3)]) (sq_nonneg a)
    have hpow : a ^ 2 * r ^ (3 : ℕ) = C ^ 2 * r ^ (3 - 2 * U.α) := by
      have hsquare : (r ^ (-U.α)) ^ (2 : ℕ) = r ^ (-2 * U.α) := by
        rw [← Real.rpow_natCast (r ^ (-U.α)), ← Real.rpow_mul hr.le]
        push_cast
        congr 1
        ring
      dsimp [a]
      rw [mul_pow, hsquare, ← Real.rpow_natCast r, mul_assoc, ← Real.rpow_add hr]
      push_cast
      congr 2
      ring
    calc
      _ ≤ (32 * M + 1) * (a ^ 2 * r ^ (3 : ℕ)) := by linarith only [hb2, show (2 * a) ^ 2 * (M * (2 * r) ^ 3) = 32 * M * (a ^ 2 * r ^ (3 : ℕ)) by ring]
      _ = (C ^ 2 * (32 * M + 1)) * r ^ (3 - 2 * U.α) := by rw [hpow]; ring
      _ ≤ (C ^ 2 * (32 * M + 1)) * r ^ (-1 + 2 * d) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [K]
        have hm2 : 0 ≤ (4 * (8 * M + 1) ^ 2 - (32 * M + 1)) := by nlinarith [sq_nonneg M]
        nlinarith [mul_nonneg (sq_nonneg C) hm2]


end RieszChaos.ProofsB
