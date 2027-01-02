module

public import VPFPChaos.Tracking.Core.Kolm.NoiseMoments

/-!
# Noise time-integrals: pointwise inequalities, integrability and expectation bounds

For a path `w` the noise `u ↦ ‖trkS2_noise ν w s u‖` is continuous.  Writing
`J = ∫_s^{s+h} ‖n_u‖ du`, `Q_q = ∫_s^{s+h} ‖n_u‖^q du` and `x = ‖n_{s+h}‖`, this file proves
`J² ≤ h Q₂`, `J³ ≤ h² Q₃`, `x J ≤ (h x² + Q₂)/2`, the integrability of `w ↦ Q_q(w)`, and the
expectation bounds `E Q_q ≤ C h^{1+q/2}` and `E ‖n_{s+h}‖^q = C h^{q/2}` (from the Wiener law).
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open scoped NNReal
open Set

lemma trkCK_noise_cont_u (ν s : ℝ) (w : C(ℝ≥0, Pos)) :
    Continuous (fun u : ℝ => ‖trkS2_noise ν w s u‖) :=
  (trkS2_noise_continuous ν w s).norm

/-- `J² ≤ h Q₂` for the noise time-integrals. -/
lemma trkCK_J_sq_le {ν s h : ℝ} (w : C(ℝ≥0, Pos)) (hh : 0 < h) :
    (∫ u in s..s + h, ‖trkS2_noise ν w s u‖) ^ 2 ≤
      h * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2 := by
  have := trkCK_sq_int_le (trkCK_noise_cont_u ν s w) (fun u => norm_nonneg _)
    (a := s) (b := s + h) (by linarith)
  simpa only [add_sub_cancel_left] using this

/-- `J³ ≤ h² Q₃` for the noise time-integrals. -/
lemma trkCK_J_cube_le {ν s h : ℝ} (w : C(ℝ≥0, Pos)) (hh : 0 < h) :
    (∫ u in s..s + h, ‖trkS2_noise ν w s u‖) ^ 3 ≤
      h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3 := by
  have := trkCK_cube_int_le (trkCK_noise_cont_u ν s w) (fun u => norm_nonneg _)
    (a := s) (b := s + h) (by linarith)
  simpa only [add_sub_cancel_left] using this

/-- `x J ≤ (h x² + Q₂)/2` where `x = ‖n_{s+h}‖`. -/
lemma trkCK_xJ_le {ν s h : ℝ} (w : C(ℝ≥0, Pos)) (hh : 0 < h) :
    ‖trkS2_noise ν w s (s + h)‖ * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖) ≤
      (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2 + ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) / 2 := by
  have hc := trkCK_noise_cont_u ν s w
  set x := ‖trkS2_noise ν w s (s + h)‖ with hx
  have hI1 : IntervalIntegrable (fun u => x * ‖trkS2_noise ν w s u‖) volume s (s + h) :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun u => (x ^ 2 + ‖trkS2_noise ν w s u‖ ^ 2) / 2) volume s (s + h) :=
    ((continuous_const.add (hc.pow 2)).div_const 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith : s ≤ s + h) hI1 hI2
    (fun u _ => by nlinarith [sq_nonneg (x - ‖trkS2_noise ν w s u‖)])
  have e1 : ∫ u in s..s + h, x * ‖trkS2_noise ν w s u‖ =
      x * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ :=
    intervalIntegral.integral_const_mul x _
  have e2 : ∫ u in s..s + h, (x ^ 2 + ‖trkS2_noise ν w s u‖ ^ 2) / 2 =
      (h * x ^ 2 + ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) / 2 := by
    have hI3 : IntervalIntegrable (fun u => ‖trkS2_noise ν w s u‖ ^ 2) volume s (s + h) :=
      (hc.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const hI3]
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  linarith [hmono, e1, e2]

/-- Integrability in `w` of the noise time-integral `∫_s^{s+h} ‖n_u‖^q du`. -/
lemma trkCK_Jq_integrable {ν : ℝ} (hν : 0 ≤ ν) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ q) W := by
  have hI := (trkCK_noise_prod_integrable hν hW hs hh hq).integral_prod_left
  refine hI.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [intervalIntegral.integral_of_le (by linarith : s ≤ s + h), Function.uncurry]

/-- Expectation of the noise time-integral: `E ∫_s^{s+h} ‖n_u‖^q du ≤ C h^{1+q/2}`. -/
lemma trkCK_Jq_expect {ν : ℝ} (hν : 0 ≤ ν) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {q : ℝ} (hq : 0 ≤ q) :
    ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ q) ∂W ≤
      (Real.sqrt (2 * ν)) ^ q * trkCK_cstd q * (h * h ^ (q / 2)) := by
  rw [trkCK_noise_fubini hν hW hs hh hq]
  have hcf : Continuous (fun u : ℝ => (u - s) ^ (q / 2)) :=
    (continuous_id.sub continuous_const).rpow_const
      (fun _ => Or.inr (div_nonneg hq (by norm_num)))
  have hI1 : IntervalIntegrable
      (fun u : ℝ => (Real.sqrt (2 * ν)) ^ q * (u - s) ^ (q / 2) * trkCK_cstd q) volume s (s + h) :=
    ((continuous_const.mul hcf).mul continuous_const).intervalIntegrable _ _
  have hI2 : IntervalIntegrable
      (fun _ : ℝ => (Real.sqrt (2 * ν)) ^ q * trkCK_cstd q * h ^ (q / 2)) volume s (s + h) :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by linarith : s ≤ s + h) hI1 hI2
    (fun u hu => by
      have h1 : (u - s) ^ (q / 2) ≤ h ^ (q / 2) :=
        Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2]) (div_nonneg hq (by norm_num))
      have h2 : (0:ℝ) ≤ (Real.sqrt (2 * ν)) ^ q * trkCK_cstd q := by
        refine mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ?_
        exact integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
      have := mul_le_mul_of_nonneg_left h1 h2
      calc (Real.sqrt (2 * ν)) ^ q * (u - s) ^ (q / 2) * trkCK_cstd q
          = (Real.sqrt (2 * ν)) ^ q * trkCK_cstd q * (u - s) ^ (q / 2) := by ring
        _ ≤ (Real.sqrt (2 * ν)) ^ q * trkCK_cstd q * h ^ (q / 2) := this)
  have e : ∫ _u in s..s + h, (Real.sqrt (2 * ν)) ^ q * trkCK_cstd q * h ^ (q / 2) =
      h * ((Real.sqrt (2 * ν)) ^ q * trkCK_cstd q * h ^ (q / 2)) := by
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  rw [e] at hmono
  exact hmono.trans (le_of_eq (by ring))

/-- Moment of the endpoint noise: `E ‖n_{s+h}‖^q = (√(2ν))^q h^{q/2} cstd q`. -/
lemma trkCK_x_expect {ν : ℝ} (hν : 0 ≤ ν) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {q : ℝ} (hq : 0 ≤ q) :
    ∫ w, ‖trkS2_noise ν w s (s + h)‖ ^ q ∂W =
      (Real.sqrt (2 * ν)) ^ q * h ^ (q / 2) * trkCK_cstd q := by
  rw [trkCK_noise_moment hν hW hs (by linarith : s ≤ s + h) hq, add_sub_cancel_left]

end VPFPChaos.Tracking.Core
