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

lemma trkCK_cstd_nonneg (q : ℝ) : 0 ≤ trkCK_cstd q :=
  integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _

lemma trkCK_coef_nonneg (ν q : ℝ) : 0 ≤ (Real.sqrt (2 * ν)) ^ q * trkCK_cstd q :=
  mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (trkCK_cstd_nonneg q)

/-- The monomial majorant is integrable in the Wiener variable. -/
theorem trkCK_maj_integrable {ν : ℝ} (hν : 0 ≤ ν) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {s h : ℝ} (hs : 0 ≤ s) (hh0 : 0 < h) (a1 a2 a3 a4 a5 a6 : ℝ) :
    Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
        + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)
        + a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)
        + a4 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)
        + a5 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖)
        + a6 * h ^ 2) W := by
  have hW' := hW.isProbabilityMeasure
  have hsx : s ≤ s + h := by linarith
  have hh0' : 0 ≤ h := hh0.le
  have ix3 : Integrable (fun w => ‖trkS2_noise ν w s (s + h)‖ ^ 3) W := by
    have := trkCK_noise_integrable (ν := ν) hW hs hsx (q := 3) (by norm_num)
    simpa only [trkCK_rp3] using this
  have ix2 : Integrable (fun w => ‖trkS2_noise ν w s (s + h)‖ ^ 2) W := by
    have := trkCK_noise_integrable (ν := ν) hW hs hsx (q := 2) (by norm_num)
    simpa only [trkCK_rp2] using this
  have iQ2 : Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) W := by
    have := trkCK_Jq_integrable hν hW hs hh0' (q := 2) (by norm_num)
    simpa only [trkCK_rp2] using this
  have iQ3 : Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3) W := by
    have := trkCK_Jq_integrable hν hW hs hh0' (q := 3) (by norm_num)
    simpa only [trkCK_rp3] using this
  have iJ : Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖) W := by
    have := trkCK_Jq_integrable hν hW hs hh0' (q := 1) (by norm_num)
    simpa only [trkCK_rp1, pow_one] using this
  have I1 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3) W := ix3.const_mul a1
  have I2 : Integrable (fun w => a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)) W :=
    (ix2.const_mul h).const_mul a2
  have I3 : Integrable (fun w => a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)) W :=
    iQ2.const_mul a3
  have I4 : Integrable (fun w => a4 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)) W :=
    (iQ3.const_mul _).const_mul a4
  have I5 : Integrable (fun w => a5 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖)) W := iJ.const_mul a5
  have I6 : Integrable (fun _ : C(ℝ≥0, Pos) => a6 * h ^ 2) W := integrable_const _
  have J1 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
      + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)) W := I1.add I2
  have J2 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
      + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)
      + a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)) W := J1.add I3
  have J3 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
      + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)
      + a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)
      + a4 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)) W := J2.add I4
  have J4 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
      + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)
      + a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)
      + a4 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)
      + a5 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖)) W := J3.add I5
  exact J4.add I6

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
      (a1 * ((Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3)
        + a2 * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2)
        + a3 * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2)
        + a4 * ((Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3)
        + a5 * ((Real.sqrt (2 * ν)) ^ 1 * trkCK_cstd 1)
        + a6) * h ^ ((3 : ℝ) / 2) := by
  have hW' := hW.isProbabilityMeasure
  have hsx : s ≤ s + h := by linarith
  have hh0' : 0 ≤ h := hh0.le
  have ix3 : Integrable (fun w => ‖trkS2_noise ν w s (s + h)‖ ^ 3) W := by
    have := trkCK_noise_integrable (ν := ν) hW hs hsx (q := 3) (by norm_num)
    simpa only [trkCK_rp3] using this
  have ix2 : Integrable (fun w => ‖trkS2_noise ν w s (s + h)‖ ^ 2) W := by
    have := trkCK_noise_integrable (ν := ν) hW hs hsx (q := 2) (by norm_num)
    simpa only [trkCK_rp2] using this
  have iQ2 : Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) W := by
    have := trkCK_Jq_integrable hν hW hs hh0' (q := 2) (by norm_num)
    simpa only [trkCK_rp2] using this
  have iQ3 : Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3) W := by
    have := trkCK_Jq_integrable hν hW hs hh0' (q := 3) (by norm_num)
    simpa only [trkCK_rp3] using this
  have iJ : Integrable (fun w => ∫ u in s..s + h, ‖trkS2_noise ν w s u‖) W := by
    have := trkCK_Jq_integrable hν hW hs hh0' (q := 1) (by norm_num)
    simpa only [trkCK_rp1, pow_one] using this
  have I1 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3) W := ix3.const_mul a1
  have I2 : Integrable (fun w => a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)) W :=
    (ix2.const_mul h).const_mul a2
  have I3 : Integrable (fun w => a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)) W :=
    iQ2.const_mul a3
  have I4 : Integrable (fun w => a4 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)) W :=
    (iQ3.const_mul _).const_mul a4
  have I5 : Integrable (fun w => a5 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖)) W := iJ.const_mul a5
  have I6 : Integrable (fun _ : C(ℝ≥0, Pos) => a6 * h ^ 2) W := integrable_const _
  have J1 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
      + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)) W := I1.add I2
  have J2 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
      + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)
      + a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)) W := J1.add I3
  have J3 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
      + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)
      + a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)
      + a4 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)) W := J2.add I4
  have J4 : Integrable (fun w => a1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
      + a2 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)
      + a3 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)
      + a4 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)
      + a5 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖)) W := J3.add I5
  rw [integral_add J4 I6, integral_add J3 I5, integral_add J2 I4, integral_add J1 I3,
    integral_add I1 I2]
  have ex3 : ∫ w, ‖trkS2_noise ν w s (s + h)‖ ^ 3 ∂W =
      (Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3 * h ^ ((3 : ℝ) / 2) := by
    have := trkCK_x_expect hν hW hs hh0' (q := 3) (by norm_num)
    simp only [trkCK_rp3] at this
    rw [this]; ring
  have ex2 : ∫ w, ‖trkS2_noise ν w s (s + h)‖ ^ 2 ∂W =
      (Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2 * h ^ ((2 : ℝ) / 2) := by
    have := trkCK_x_expect hν hW hs hh0' (q := 2) (by norm_num)
    simp only [trkCK_rp2] at this
    rw [this]; ring
  have eQ2 : ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) ∂W ≤
      (Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2 * (h * h ^ ((2 : ℝ) / 2)) := by
    have := trkCK_Jq_expect hν hW hs hh0' (q := 2) (by norm_num)
    simpa only [trkCK_rp2] using this
  have eQ3 : ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3) ∂W ≤
      (Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3 * (h * h ^ ((3 : ℝ) / 2)) := by
    have := trkCK_Jq_expect hν hW hs hh0' (q := 3) (by norm_num)
    simpa only [trkCK_rp3] using this
  have eJ : ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖) ∂W ≤
      (Real.sqrt (2 * ν)) ^ 1 * trkCK_cstd 1 * (h * h ^ ((1 : ℝ) / 2)) := by
    have := trkCK_Jq_expect hν hW hs hh0' (q := 1) (by norm_num)
    simpa only [trkCK_rp1, pow_one] using this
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
  have hA1 : 0 ≤ Real.sqrt (2 * ν) ^ 1 * trkCK_cstd 1 := by
    simpa only [trkCK_rp1, pow_one] using trkCK_coef_nonneg ν 1
  have hA2 : 0 ≤ Real.sqrt (2 * ν) ^ 2 * trkCK_cstd 2 := by
    simpa only [trkCK_rp2] using trkCK_coef_nonneg ν 2
  have hA3 : 0 ≤ Real.sqrt (2 * ν) ^ 3 * trkCK_cstd 3 := by
    simpa only [trkCK_rp3] using trkCK_coef_nonneg ν 3
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, smul_eq_mul]
  rw [ex3, ex2]
  have t1 : a1 * ((Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3 * h ^ ((3 : ℝ) / 2))
      = a1 * ((Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3) * h ^ ((3 : ℝ) / 2) := by ring
  have t2 : a2 * (h * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2 * h ^ ((2 : ℝ) / 2)))
      ≤ a2 * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2) * h ^ ((3 : ℝ) / 2) := by
    calc a2 * (h * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2 * h ^ ((2 : ℝ) / 2)))
        = a2 * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2) * (h * h ^ ((2 : ℝ) / 2)) := by ring
      _ ≤ a2 * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2) * h ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left p2 (mul_nonneg ha2 hA2)
  have t3 : a3 * ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) ∂W
      ≤ a3 * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2) * h ^ ((3 : ℝ) / 2) := by
    calc a3 * ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2) ∂W
        ≤ a3 * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2 * (h * h ^ ((2 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left eQ2 ha3
      _ = a3 * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2) * (h * h ^ ((2 : ℝ) / 2)) := by ring
      _ ≤ a3 * ((Real.sqrt (2 * ν)) ^ 2 * trkCK_cstd 2) * h ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left p2 (mul_nonneg ha3 hA2)
  have t4 : a4 * (h ^ 2 * ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3) ∂W)
      ≤ a4 * ((Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3) * h ^ ((3 : ℝ) / 2) := by
    have hh2 : (0 : ℝ) ≤ h ^ 2 := sq_nonneg h
    have h2 : h ^ 2 ≤ 1 := by nlinarith
    have hX : h ^ 2 * ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3) ∂W
        ≤ (Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3 * (h * h ^ ((3 : ℝ) / 2)) * h ^ 2 := by
      have := mul_le_mul_of_nonneg_left eQ3 hh2
      linarith [this]
    have hY : (Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3 * (h * h ^ ((3 : ℝ) / 2)) * h ^ 2
        ≤ (Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3 * h ^ ((3 : ℝ) / 2) := by
      have hc := hA3
      have hq : (h * h ^ ((3 : ℝ) / 2)) * h ^ 2 ≤ h ^ ((3 : ℝ) / 2) := by
        have hn : 0 ≤ h * h ^ ((3 : ℝ) / 2) := mul_nonneg hh0' (Real.rpow_nonneg hh0' _)
        nlinarith [p3, h2, hn, Real.rpow_nonneg hh0' ((3 : ℝ) / 2)]
      have := mul_le_mul_of_nonneg_left hq hc
      linarith [this]
    have := mul_le_mul_of_nonneg_left (hX.trans hY) ha4
    calc a4 * (h ^ 2 * ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3) ∂W)
        ≤ a4 * ((Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3 * h ^ ((3 : ℝ) / 2)) := this
      _ = a4 * ((Real.sqrt (2 * ν)) ^ 3 * trkCK_cstd 3) * h ^ ((3 : ℝ) / 2) := by ring
  have t5 : a5 * ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖) ∂W
      ≤ a5 * ((Real.sqrt (2 * ν)) ^ 1 * trkCK_cstd 1) * h ^ ((3 : ℝ) / 2) := by
    calc a5 * ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖) ∂W
        ≤ a5 * ((Real.sqrt (2 * ν)) ^ 1 * trkCK_cstd 1 * (h * h ^ ((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left eJ ha5
      _ = a5 * ((Real.sqrt (2 * ν)) ^ 1 * trkCK_cstd 1) * (h * h ^ ((1 : ℝ) / 2)) := by ring
      _ = a5 * ((Real.sqrt (2 * ν)) ^ 1 * trkCK_cstd 1) * h ^ ((3 : ℝ) / 2) := by rw [p1]
  have t6 : a6 * h ^ 2 ≤ a6 * h ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_left p6 ha6
  nlinarith [t1, t2, t3, t4, t5, t6]

end VPFPChaos.Tracking.Core
