module

public import VPFPChaos.Tracking.Core.Kolm.ExpNoise

/-!
# Expectation of the monomial majorant of the pointwise Taylor error

The integrand `a1 x³ + a2 h x² + a3 Q₂ + a4 h² Q₃ + a5 J + a6 h²` (with `x = ‖n_{s+h}‖`,
`Q_q = ∫_s^{s+h} ‖n_u‖^q du`, `J = Q_1`) has expectation at most a constant times `h^{3/2}`
for `0 < h ≤ 1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open scoped NNReal
open Set

lemma trkCK_rp1 (x : ℝ) : x ^ (1 : ℝ) = x ^ 1 := by
  rw [← Real.rpow_natCast]; norm_num

lemma trkCK_rp2 (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [← Real.rpow_natCast]; norm_num

lemma trkCK_rp3 (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by
  rw [← Real.rpow_natCast]; norm_num

/-- Monotonicity of powers of `h ∈ (0, 1]` above the exponent `3/2`. -/
lemma trkCK_pow_le_three_halves {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {p : ℝ} (hp : 3 / 2 ≤ p) :
    h ^ p ≤ h ^ ((3 : ℝ) / 2) :=
  Real.rpow_le_rpow_of_exponent_ge h0 h1 hp

/-- The expectation of the monomial majorant is at most a constant times `h^{3/2}`. -/
theorem trkCK_maj_int {ν : ℝ} (hν : 0 ≤ ν) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {s h : ℝ} (hs : 0 ≤ s) (hh0 : 0 < h) (hh1 : h ≤ 1) (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6) :
    ∫ w, (a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
        + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)
        + a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)
        + a4 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)
        + a5 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖)
        + a6 * h ^ 2) ∂W ≤
      (a1 * ((Real.sqrt (2 * ν)) ^ (3 : ℝ) * trkCK_cstd 3)
        + a2 * ((Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2)
        + a3 * ((Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2)
        + a4 * ((Real.sqrt (2 * ν)) ^ (3 : ℝ) * trkCK_cstd 3)
        + a5 * ((Real.sqrt (2 * ν)) ^ (1 : ℝ) * trkCK_cstd 1)
        + a6) * h ^ ((3 : ℝ) / 2) := by
  have hW' := hW.isProbabilityMeasure
  have hsx : s ≤ s + h := by linarith
  have hh0' : 0 ≤ h := hh0.le
  -- integrability
  have ix3 : Integrable (fun w => ‖trkS2_noise ν w s (s + h)‖ ^ 3) W := by
    have := trkCK_noise_integrable hW hs hsx (q := 3) (by norm_num)
    simpa only [trkCK_rp3] using this
  have ix2 : Integrable (fun w => ‖trkS2_noise ν w s (s + h)‖ ^ 2) W := by
    have := trkCK_noise_integrable hW hs hsx (q := 2) (by norm_num)
    simpa only [trkCK_rp2] using this
  have iQ2 : Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) W := by
    have := trkCK_Jq_integrable hν hW hs hh0' (q := 2) (by norm_num)
    simpa only [trkCK_rp2] using this
  have iQ3 : Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3) W := by
    have := trkCK_Jq_integrable hν hW hs hh0' (q := 3) (by norm_num)
    simpa only [trkCK_rp3] using this
  have iJ : Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖) W := by
    have := trkCK_Jq_integrable hν hW hs hh0' (q := 1) (by norm_num)
    simpa only [trkCK_rp1] using this
  have I1 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3) W := ix3.const_mul a1
  have I2 : Integrable (fun w => a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)) W :=
    (ix2.const_mul h).const_mul a2
  have I3 : Integrable (fun w => a3 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) W :=
    iQ2.const_mul a3
  have I4 : Integrable (fun w => a4 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)) W :=
    (iQ3.const_mul _).const_mul a4
  have I5 : Integrable (fun w => a5 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖) W := iJ.const_mul a5
  have I6 : Integrable (fun _ : C(ℝ≥0, Pos) => a6 * h ^ 2) W := integrable_const _
  rw [integral_add ((((I1.add I2).add I3).add I4).add I5) I6,
    integral_add (((I1.add I2).add I3).add I4) I5, integral_add ((I1.add I2).add I3) I4,
    integral_add (I1.add I2) I3, integral_add I1 I2]
  -- expectations
  have ex3 : ∫ w, ‖trkS2_noise ν w s (s + h)‖ ^ 3 ∂W =
      (Real.sqrt (2 * ν)) ^ (3 : ℝ) * trkCK_cstd 3 * h ^ ((3 : ℝ) / 2) := by
    have := trkCK_x_expect hν hW hs hh0' (q := 3) (by norm_num)
    simp only [trkCK_rp3] at this
    rw [this]; ring
  have ex2 : ∫ w, ‖trkS2_noise ν w s (s + h)‖ ^ 2 ∂W =
      (Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2 * h ^ ((2 : ℝ) / 2) := by
    have := trkCK_x_expect hν hW hs hh0' (q := 2) (by norm_num)
    simp only [trkCK_rp2] at this
    rw [this]; ring
  have eQ2 : ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) ∂W ≤
      (Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2 * (h * h ^ ((2 : ℝ) / 2)) := by
    have := trkCK_Jq_expect hν hW hs hh0' (q := 2) (by norm_num)
    exact this
  have eQ3 : ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3) ∂W ≤
      (Real.sqrt (2 * ν)) ^ (3 : ℝ) * trkCK_cstd 3 * (h * h ^ ((3 : ℝ) / 2)) := by
    have := trkCK_Jq_expect hν hW hs hh0' (q := 3) (by norm_num)
    exact this
  have eJ : ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖) ∂W ≤
      (Real.sqrt (2 * ν)) ^ (1 : ℝ) * trkCK_cstd 1 * (h * h ^ ((1 : ℝ) / 2)) := by
    have := trkCK_Jq_expect hν hW hs hh0' (q := 1) (by norm_num)
    simp only [trkCK_rp1] at this
    exact this
  -- exponent bookkeeping
  have p2 : h * h ^ ((2 : ℝ) / 2) ≤ h ^ ((3 : ℝ) / 2) := by
    have := trkCK_pow_le_three_halves hh0 hh1 (p := (1 : ℝ) + (2 : ℝ) / 2) (by norm_num)
    rwa [Real.rpow_add hh0, Real.rpow_one] at this
  have p3 : h * h ^ ((3 : ℝ) / 2) ≤ h ^ ((3 : ℝ) / 2) := by
    have := trkCK_pow_le_three_halves hh0 hh1 (p := (1 : ℝ) + (3 : ℝ) / 2) (by norm_num)
    rwa [Real.rpow_add hh0, Real.rpow_one] at this
  have p1 : h * h ^ ((1 : ℝ) / 2) = h ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hh0.le (by norm_num)]
    norm_num
  have p6 : h ^ 2 ≤ h ^ ((3 : ℝ) / 2) := by
    rw [← trkCK_rp2]
    exact trkCK_pow_le_three_halves hh0 hh1 (by norm_num)
  have hH : 0 ≤ h ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hh0' _
  -- assemble
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, smul_eq_mul,
    integral_const_mul]
  rw [ex3, ex2]
  have b2 : h * ((Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2 * h ^ ((2 : ℝ) / 2))
      ≤ (Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2 * h ^ ((3 : ℝ) / 2) := by
    have hc : 0 ≤ (Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2 := by
      refine mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ?_
      exact integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
    nlinarith [mul_le_mul_of_nonneg_left p2 hc]
  have b3 : (Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2 * (h * h ^ ((2 : ℝ) / 2))
      ≤ (Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2 * h ^ ((3 : ℝ) / 2) := by
    have hc : 0 ≤ (Real.sqrt (2 * ν)) ^ (2 : ℝ) * trkCK_cstd 2 := by
      refine mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ?_
      exact integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
    exact mul_le_mul_of_nonneg_left p2 hc
  have b4 : (Real.sqrt (2 * ν)) ^ (3 : ℝ) * trkCK_cstd 3 * (h ^ 2 * (h * h ^ ((3 : ℝ) / 2)))
      ≤ (Real.sqrt (2 * ν)) ^ (3 : ℝ) * trkCK_cstd 3 * h ^ ((3 : ℝ) / 2) := by
    have hc : 0 ≤ (Real.sqrt (2 * ν)) ^ (3 : ℝ) * trkCK_cstd 3 := by
      refine mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ?_
      exact integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
    have h2 : h ^ 2 ≤ 1 := by nlinarith
    have hx : 0 ≤ h * h ^ ((3 : ℝ) / 2) := mul_nonneg hh0' hH
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hx) hc
    have p3' := mul_le_mul_of_nonneg_left p3 hc
    linarith [this, p3']
  sorry

end VPFPChaos.Tracking.Core
