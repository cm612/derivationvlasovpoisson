module

public import CoulombCutoff.Long.S7Fluct.HighFreqAux
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian estimates for the high frequencies (rev3 §7)

Proof of the high-frequency bound of Theorem 4 (rev3 L2289-2300, R3.7.6; node B.7.6): majorise
`1_{|ξ| ≤ 2R}` by `e^{4 - |ξ|²/R²}` and integrate `|Z^♯|²` against the Gaussian.

* `integral_gauss_cos`: `∫_{ℝ⁶} e^{-b|ξ|²} cos⟨ξ, x⟩ dξ = (π/b)³ e^{-|x|²/(4b)}` (from Mathlib's
  Gaussian Fourier transform on `ℝ³`, `GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace`);
* `gauss_energy_le`: `∫ e^{-b|ξ|²} |∑_i e^{-i⟨ξ,x_i⟩} - N ν̂(ξ)|² ≤ 2 ∑_{i,j} (π/b)³ e^{-|x_i-x_j|²/(4b)}
  + 2 N² M (2π)⁶` for a measure `ν` of mass `≤ 1` with `ν ≤ M dz`;
* `gauss_sum_le_count`: `∑_j e^{-|x_i - x_j|²/(4ρ²)} ≤ K C_b` when every ball of radius `ρ` holds at
  most `C_b` points;
* `high_frequency_bound_aux`: the statement of `high_frequency_bound`.

Differs from the paper: the paper's Plancherel step for `f_t` is replaced by the same Gaussian
computation (`∫∫ (π/b)³ e^{-|y-y'|²/(4b)} dν dν ≤ M (2π)⁶`), with `‖f_t‖_∞ ≤ M` from
`vp_bounds_long`; the cross term is removed by `|u - v|² ≤ 2|u|² + 2|v|²` (factor 2); the
covering of a ball of radius `k/R` by `O((1+k)⁶)` balls is replaced by averaging over balls of
radius `1/R` (`gauss_sum_le_count`).

Main declarations: `integral_gauss_cos`, `gauss_energy_le`, `gauss_sum_le_count`,
`high_frequency_bound_aux`.
-/

@[expose] public section

namespace CoulombCutoff

namespace HighFreqGauss

open MeasureTheory

/-- The Gaussian Fourier transform on `ℝ³`: `∫ e^{-b|v|² - i w·v} dv = (π/b)^{3/2} e^{-|w|²/(4b)}`. -/
theorem gauss_factor {b : ℝ} (hb : 0 < b) (w : Pos) :
    ∫ v : Pos, Complex.exp (-(b : ℂ) * ‖v‖ ^ 2 + (-Complex.I) * (inner ℝ w v : ℝ)) =
      (((Real.pi / b) ^ (3 / 2 : ℝ) * Real.exp (-‖w‖ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb' (-Complex.I) w
  simp only [Fintype.card_fin] at this
  rw [this]
  push_cast
  rw [Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 2
  norm_num

/-- Integrability of `v ↦ e^{-b|v|² - i w·v}` on `ℝ³`. -/
theorem integrable_gauss_factor {b : ℝ} (hb : 0 < b) (w : Pos) :
    Integrable (fun v : Pos => Complex.exp (-(b : ℂ) * ‖v‖ ^ 2 + (-Complex.I) * (inner ℝ w v : ℝ))) := by
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb' (-Complex.I) w

/-- The real part of the product of the two `ℝ³` Gaussian factors is `e^{-b|ξ|²} cos⟨ξ, x⟩`. -/
theorem gauss_re_eq {b : ℝ} (x ξ : Phase) :
    (Complex.exp (-(b : ℂ) * ‖ξ.1‖ ^ 2 + (-Complex.I) * (inner ℝ x.1 ξ.1 : ℝ)) *
      Complex.exp (-(b : ℂ) * ‖ξ.2‖ ^ 2 + (-Complex.I) * (inner ℝ x.2 ξ.2 : ℝ))).re =
      Real.exp (-b * phaseNormSq ξ) * Real.cos (inner ℝ ξ.1 x.1 + inner ℝ ξ.2 x.2) := by
  rw [← Complex.exp_add]
  have e : -(b : ℂ) * ‖ξ.1‖ ^ 2 + (-Complex.I) * (inner ℝ x.1 ξ.1 : ℝ) +
      (-(b : ℂ) * ‖ξ.2‖ ^ 2 + (-Complex.I) * (inner ℝ x.2 ξ.2 : ℝ)) =
      ((-b * phaseNormSq ξ : ℝ) : ℂ) + ((-(inner ℝ ξ.1 x.1 + inner ℝ ξ.2 x.2) : ℝ) : ℂ) * Complex.I := by
    unfold phaseNormSq
    rw [real_inner_comm x.1, real_inner_comm x.2]
    push_cast; ring
  rw [e, Complex.exp_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero, Complex.add_im, Complex.mul_I_im, zero_add, Real.cos_neg]

/-- Integrability of the complex Gaussian on `ℝ⁶ = ℝ³ × ℝ³`. -/
theorem integrable_gauss_phase {b : ℝ} (hb : 0 < b) (x : Phase) :
    Integrable (fun ξ : Phase => Complex.exp (-(b : ℂ) * ‖ξ.1‖ ^ 2 + (-Complex.I) * (inner ℝ x.1 ξ.1 : ℝ)) *
      Complex.exp (-(b : ℂ) * ‖ξ.2‖ ^ 2 + (-Complex.I) * (inner ℝ x.2 ξ.2 : ℝ))) := by
  rw [Measure.volume_eq_prod]
  exact (integrable_gauss_factor hb x.1).mul_prod (integrable_gauss_factor hb x.2)

/-- **Gaussian Fourier transform on `ℝ⁶`**: `∫ e^{-b|ξ|²} cos⟨ξ, x⟩ dξ = (π/b)³ e^{-|x|²/(4b)}`. -/
theorem integral_gauss_cos {b : ℝ} (hb : 0 < b) (x : Phase) :
    ∫ ξ : Phase, Real.exp (-b * phaseNormSq ξ) * Real.cos (inner ℝ ξ.1 x.1 + inner ℝ ξ.2 x.2) =
      (Real.pi / b) ^ 3 * Real.exp (-phaseNormSq x / (4 * b)) := by
  have h := integral_re (integrable_gauss_phase hb x)
  simp only [RCLike.re_to_complex, gauss_re_eq] at h
  rw [h, Measure.volume_eq_prod, integral_prod_mul (L := ℂ)
    (fun v : Pos => Complex.exp (-(b : ℂ) * ‖v‖ ^ 2 + (-Complex.I) * (inner ℝ x.1 v : ℝ)))
    (fun v : Pos => Complex.exp (-(b : ℂ) * ‖v‖ ^ 2 + (-Complex.I) * (inner ℝ x.2 v : ℝ))), gauss_factor hb, gauss_factor hb, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have hpb : 0 < Real.pi / b := by positivity
  have e : (Real.pi / b) ^ (3 / 2 : ℝ) * (Real.pi / b) ^ (3 / 2 : ℝ) = (Real.pi / b) ^ 3 := by
    rw [← Real.rpow_add hpb]; norm_num
  unfold phaseNormSq
  rw [show -(‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) / (4 * b) = -‖x.1‖ ^ 2 / (4 * b) + -‖x.2‖ ^ 2 / (4 * b) by ring,
    Real.exp_add, ← e]
  ring

/-- Integrability of `ξ ↦ e^{-b|ξ|²} cos⟨ξ, x⟩`. -/
theorem integrable_gauss_cos {b : ℝ} (hb : 0 < b) (x : Phase) :
    Integrable (fun ξ : Phase => Real.exp (-b * phaseNormSq ξ) *
      Real.cos (inner ℝ ξ.1 x.1 + inner ℝ ξ.2 x.2)) := by
  have h := (integrable_gauss_phase hb x).re
  simpa only [RCLike.re_to_complex, gauss_re_eq] using h

/-- `|ξ|² ≥ 0`. -/
theorem phaseNormSq_nonneg (a : Phase) : 0 ≤ phaseNormSq a := by unfold phaseNormSq; positivity

/-- Continuity of `ξ ↦ |ξ|²`. -/
theorem continuous_phaseNormSq : Continuous phaseNormSq := by unfold phaseNormSq; fun_prop

/-- `|a - b|² = |b - a|²`. -/
theorem phaseNormSq_sub_comm (a b : Phase) : phaseNormSq (a - b) = phaseNormSq (b - a) := by
  unfold phaseNormSq
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [norm_sub_rev a.1, norm_sub_rev a.2]

/-- `|a + b|² ≤ 2|a|² + 2|b|²`. -/
theorem phaseNormSq_add_le (a b : Phase) :
    phaseNormSq (a + b) ≤ 2 * phaseNormSq a + 2 * phaseNormSq b := by
  unfold phaseNormSq
  simp only [Prod.fst_add, Prod.snd_add]
  have h1 := norm_add_le a.1 b.1
  have h2 := norm_add_le a.2 b.2
  nlinarith [norm_nonneg (a.1 + b.1), norm_nonneg (a.2 + b.2), norm_nonneg a.1, norm_nonneg b.1,
    norm_nonneg a.2, norm_nonneg b.2, sq_nonneg (‖a.1‖ - ‖b.1‖), sq_nonneg (‖a.2‖ - ‖b.2‖)]

/-- Integrability of the shifted Gaussian `y ↦ e^{-b|y - c|²}`. -/
theorem integrable_gauss_shift {b : ℝ} (hb : 0 < b) (c : Phase) :
    Integrable (fun y : Phase => Real.exp (-b * phaseNormSq (y - c))) := by
  have h := integrable_gauss_cos hb 0
  simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_right, add_zero, Real.cos_zero,
    mul_one] at h
  rw [Measure.volume_eq_prod] at h ⊢
  exact h.comp_sub_right c

/-- `∫ e^{-b|y - c|²} dy = (π/b)³` on `ℝ⁶`. -/
theorem integral_gauss_shift {b : ℝ} (hb : 0 < b) (c : Phase) :
    ∫ y : Phase, Real.exp (-b * phaseNormSq (y - c)) = (Real.pi / b) ^ 3 := by
  have h := integral_gauss_cos hb 0
  simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_right, add_zero, Real.cos_zero,
    mul_one] at h
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_sub_right_eq_self (fun y => Real.exp (-b * phaseNormSq y)) c, h]
  simp [phaseNormSq]

/-- **Gaussian sums under ball counts**: if every Euclidean ball of radius `ρ` contains at most
`C_b` of the points `x_j`, then `∑_j e^{-|x_i - x_j|²/(4ρ²)} ≤ K C_b` with an absolute constant `K`.
Each term is at most `e^{1/4}` times the average of `e^{-|x_i - y|²/(8ρ²)}` over the ball
`B(x_j, ρ)`; the balls overlap at most `C_b` times, and the Gaussian integral is `(8πρ²)³`. -/
theorem gauss_sum_le_count : ∃ K : ℝ, 0 ≤ K ∧ ∀ {N : ℕ} (x : Fin N → Phase) {ρ Cb : ℝ}, 0 < ρ →
    (∀ ζ : Phase, ((Finset.univ.filter fun j => phaseNormSq (x j - ζ) < ρ ^ 2).card : ℝ) ≤ Cb) →
    ∀ i, ∑ j, Real.exp (-(phaseNormSq (x i - x j) / (4 * ρ ^ 2))) ≤ Cb * K := by
  obtain ⟨v, hv0, hvV⟩ : ∃ v : ℝ, 0 < v ∧
      (volume : Measure Phase) (Metric.ball 0 1) = ENNReal.ofReal v :=
    ⟨_, ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne,
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  refine ⟨Real.exp (1 / 4) * (8 * Real.pi) ^ 3 * 64 / v, by positivity,
    fun {N} x ρ Cb hρ hc i => ?_⟩
  have hCb : 0 ≤ Cb := (Nat.cast_nonneg _).trans (hc 0)
  have hb : 0 < 1 / (8 * ρ ^ 2) := by positivity
  set h : Phase → ℝ := fun y =>
    Real.exp (1 / 4) * Real.exp (-(1 / (8 * ρ ^ 2)) * phaseNormSq (y - x i)) with hhdef
  set S : Fin N → Set Phase := fun j => {y | phaseNormSq (x j - y) < ρ ^ 2} with hSdef
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    (isOpen_lt (continuous_phaseNormSq.comp (continuous_const.sub continuous_id))
      continuous_const).measurableSet
  have hhc : Continuous h := by
    rw [hhdef]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_phaseNormSq.comp (continuous_id.sub continuous_const))))
  have hhm : Measurable fun y => ENNReal.ofReal (h y) := ENNReal.measurable_ofReal.comp hhc.measurable
  have hpt : ∀ j, ∀ y ∈ S j, Real.exp (-(phaseNormSq (x i - x j) / (4 * ρ ^ 2))) ≤ h y := by
    intro j y hy
    simp only [hSdef, Set.mem_ofPred_eq] at hy
    have htri := phaseNormSq_add_le (x i - x j) (x j - y)
    rw [show x i - x j + (x j - y) = x i - y by abel] at htri
    rw [hhdef]
    simp only
    rw [phaseNormSq_sub_comm y, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hρ2 : 0 < ρ ^ 2 := by positivity
    have key : phaseNormSq (x i - y) / (8 * ρ ^ 2) ≤ phaseNormSq (x i - x j) / (4 * ρ ^ 2) + 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : phaseNormSq (x i - x j) / (4 * ρ ^ 2) * (8 * ρ ^ 2) = 2 * phaseNormSq (x i - x j) := by
        field_simp; ring
      nlinarith
    have e : -(1 / (8 * ρ ^ 2)) * phaseNormSq (x i - y) = -(phaseNormSq (x i - y) / (8 * ρ ^ 2)) := by
      ring
    linarith
  have hfin : Module.finrank ℝ Phase = 6 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hvolS : ∀ j, ENNReal.ofReal ((ρ / 2) ^ 6) * ENNReal.ofReal v ≤ volume (S j) := by
    intro j
    rw [← hvV]
    calc ENNReal.ofReal ((ρ / 2) ^ 6) * volume (Metric.ball (0 : Phase) 1)
        = volume (Metric.closedBall (x j) (ρ / 2)) := by
          rw [Measure.volume_eq_prod, Measure.addHaar_closedBall _ _ (by positivity), hfin]
      _ ≤ volume (S j) := by
          refine measure_mono fun y hy => ?_
          rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hy
          have h1 := (le_max_left _ _).trans hy
          have h2 := (le_max_right _ _).trans hy
          simp only [hSdef, Set.mem_ofPred_eq]
          rw [phaseNormSq_sub_comm]
          unfold phaseNormSq
          simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
          have hρ' : 0 < ρ := hρ
          nlinarith [norm_nonneg (y.1 - (x j).1), norm_nonneg (y.2 - (x j).2)]
  set g : Fin N → ℝ := fun j => Real.exp (-(phaseNormSq (x i - x j) / (4 * ρ ^ 2))) with hgdef
  have hsum : ∑ j, ENNReal.ofReal (g j) * (ENNReal.ofReal ((ρ / 2) ^ 6) * ENNReal.ofReal v) ≤
      ENNReal.ofReal Cb * ENNReal.ofReal (Real.exp (1 / 4) * (Real.pi / (1 / (8 * ρ ^ 2))) ^ 3) := by
    calc ∑ j, ENNReal.ofReal (g j) * (ENNReal.ofReal ((ρ / 2) ^ 6) * ENNReal.ofReal v)
        ≤ ∑ j, ENNReal.ofReal (g j) * volume (S j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul' le_rfl (hvolS j)
      _ = ∑ j, ∫⁻ _ in S j, ENNReal.ofReal (g j) := by simp_rw [setLIntegral_const]
      _ ≤ ∑ j, ∫⁻ y in S j, ENNReal.ofReal (h y) :=
          Finset.sum_le_sum fun j _ => setLIntegral_mono hhm
            fun y hy => ENNReal.ofReal_le_ofReal (hpt j y hy)
      _ = ∑ j, ∫⁻ y, (S j).indicator (fun y => ENNReal.ofReal (h y)) y := by
          simp_rw [lintegral_indicator (hSm _)]
      _ = ∫⁻ y, ∑ j, (S j).indicator (fun y => ENNReal.ofReal (h y)) y :=
          (lintegral_finsetSum _ fun j _ => hhm.indicator (hSm j)).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal Cb * ENNReal.ofReal (h y) := by
          refine lintegral_mono fun y => ?_
          simp only [Set.indicator_apply]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hc y))
          congr 2
      _ = ENNReal.ofReal Cb * ∫⁻ y, ENNReal.ofReal (h y) := lintegral_const_mul _ hhm
      _ = ENNReal.ofReal Cb * ENNReal.ofReal (Real.exp (1 / 4) * (Real.pi / (1 / (8 * ρ ^ 2))) ^ 3) := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_gauss_shift hb (x i)).const_mul _)
            (ae_of_all _ fun y => by simp only [Pi.zero_apply]; positivity), integral_const_mul,
            integral_gauss_shift hb]
  have eL : ∑ j, ENNReal.ofReal (g j) * (ENNReal.ofReal ((ρ / 2) ^ 6) * ENNReal.ofReal v) =
      ENNReal.ofReal ((∑ j, g j) * ((ρ / 2) ^ 6 * v)) := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  rw [eL, ← ENNReal.ofReal_mul hCb, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  have hρ6 : 0 < ρ ^ 6 := by positivity
  rw [show Cb * (Real.exp (1 / 4) * (8 * Real.pi) ^ 3 * 64 / v) =
      Cb * (Real.exp (1 / 4) * (Real.pi / (1 / (8 * ρ ^ 2))) ^ 3) / ((ρ / 2) ^ 6 * v) by
    field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  exact hsum

/-- The phase inner product `⟨ξ, y⟩ = ξ_x · x + ξ_v · v`. -/
noncomputable def phInner (ξ y : Phase) : ℝ := inner ℝ ξ.1 y.1 + inner ℝ ξ.2 y.2

/-- Linearity: `⟨ξ, a - b⟩ = ⟨ξ, a⟩ - ⟨ξ, b⟩`. -/
theorem phInner_sub (ξ a b : Phase) : phInner ξ (a - b) = phInner ξ a - phInner ξ b := by
  unfold phInner; simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring

/-- Joint continuity of the phase inner product. -/
theorem continuous_phInner : Continuous (fun p : Phase × Phase => phInner p.1 p.2) := by
  unfold phInner; fun_prop

/-- `y ↦ cos⟨ξ, y⟩` is integrable for a finite measure. -/
theorem integrable_cos_phInner (ν : Measure Phase) [IsFiniteMeasure ν] (ξ : Phase) :
    Integrable (fun y : Phase => Real.cos (phInner ξ y)) ν :=
  Integrable.of_bound (by unfold phInner; fun_prop : Continuous _).aestronglyMeasurable 1
    (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)

/-- `y ↦ sin⟨ξ, y⟩` is integrable for a finite measure. -/
theorem integrable_sin_phInner (ν : Measure Phase) [IsFiniteMeasure ν] (ξ : Phase) :
    Integrable (fun y : Phase => Real.sin (phInner ξ y)) ν :=
  Integrable.of_bound (by unfold phInner; fun_prop : Continuous _).aestronglyMeasurable 1
    (ae_of_all _ fun y => by simpa using Real.abs_sin_le_one _)

/-- `|ν̂(ξ)|² = ∫∫ cos⟨ξ, y - y'⟩ dν(y) dν(y')` for a finite measure `ν`. -/
theorem sq_add_sq_trig_integral (ν : Measure Phase) [IsFiniteMeasure ν] (ξ : Phase) :
    (∫ y, Real.cos (phInner ξ y) ∂ν) ^ 2 + (∫ y, Real.sin (phInner ξ y) ∂ν) ^ 2 =
      ∫ q, Real.cos (phInner ξ (q.1 - q.2)) ∂(ν.prod ν) := by
  have hc := integrable_cos_phInner ν ξ
  have hs := integrable_sin_phInner ν ξ
  rw [sq, sq, ← integral_prod_mul (L := ℝ) (fun y => Real.cos (phInner ξ y))
      (fun y => Real.cos (phInner ξ y)),
    ← integral_prod_mul (L := ℝ) (fun y => Real.sin (phInner ξ y)) (fun y => Real.sin (phInner ξ y)),
    ← integral_add (hc.mul_prod hc) (hs.mul_prod hs)]
  congr 1; ext q
  rw [phInner_sub, Real.cos_sub]

/-- `∫ e^{-b|ξ|²} cos⟨ξ, u⟩ dξ = (π/b)³ e^{-|u|²/(4b)}` (`integral_gauss_cos`). -/
theorem integral_gauss_phInner {b : ℝ} (hb : 0 < b) (u : Phase) :
    ∫ ξ : Phase, Real.exp (-b * phaseNormSq ξ) * Real.cos (phInner ξ u) =
      (Real.pi / b) ^ 3 * Real.exp (-phaseNormSq u / (4 * b)) :=
  integral_gauss_cos hb u

/-- Integrability of `ξ ↦ e^{-b|ξ|²} cos⟨ξ, u⟩`. -/
theorem integrable_gauss_phInner {b : ℝ} (hb : 0 < b) (u : Phase) :
    Integrable (fun ξ : Phase => Real.exp (-b * phaseNormSq ξ) * Real.cos (phInner ξ u)) :=
  integrable_gauss_cos hb u

/-- Integrability of `ξ ↦ e^{-b|ξ|²}`. -/
theorem integrable_gauss_zero {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : Phase => Real.exp (-b * phaseNormSq ξ)) := by
  simpa using integrable_gauss_shift hb 0

/-- **Gaussian energy of a bounded density**: for a measure `ν` of mass `≤ 1` with `ν ≤ M dz`,
`∫ e^{-b|ξ|²} |ν̂(ξ)|² dξ ≤ M (2π)⁶` (Fubini, the Gaussian Fourier transform, and
`∫ (π/b)³ e^{-|u|²/(4b)} du = (2π)⁶`). -/
theorem gauss_energy_measure (ν : Measure Phase) [IsFiniteMeasure ν] (hν1 : ν Set.univ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hνM : ν ≤ ENNReal.ofReal M • volume) {b : ℝ} (hb : 0 < b) :
    ∫ ξ : Phase, Real.exp (-b * phaseNormSq ξ) *
      ((∫ y, Real.cos (phInner ξ y) ∂ν) ^ 2 + (∫ y, Real.sin (phInner ξ y) ∂ν) ^ 2) ≤
      M * (2 * Real.pi) ^ 6 := by
  simp_rw [sq_add_sq_trig_integral ν, ← integral_const_mul]
  have hcont : Continuous (fun p : Phase × (Phase × Phase) =>
      Real.exp (-b * phaseNormSq p.1) * Real.cos (phInner p.1 (p.2.1 - p.2.2))) := by
    unfold phInner phaseNormSq; fun_prop
  have hint : Integrable (Function.uncurry fun (ξ : Phase) (q : Phase × Phase) =>
      Real.exp (-b * phaseNormSq ξ) * Real.cos (phInner ξ (q.1 - q.2))) (volume.prod (ν.prod ν)) := by
    refine Integrable.mono' ((integrable_gauss_zero hb).mul_prod (integrable_const (1 : ℝ)))
      hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    obtain ⟨ξ, q⟩ := p
    simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs, mul_one]
    rw [abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [integral_integral_swap hint]
  simp_rw [integral_gauss_phInner hb]
  set G : Phase × Phase → ℝ := fun q => (Real.pi / b) ^ 3 * Real.exp (-phaseNormSq (q.1 - q.2) / (4 * b))
    with hGdef
  have hGc : Continuous G := by rw [hGdef]; unfold phaseNormSq; fun_prop
  have hG0 : ∀ q, 0 ≤ G q := fun q => by rw [hGdef]; positivity
  have hb4 : 0 < 1 / (4 * b) := by positivity
  have hGb : ∀ q, G q ≤ (Real.pi / b) ^ 3 := fun q => by
    rw [hGdef]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have := phaseNormSq_nonneg (q.1 - q.2)
    have : 0 ≤ phaseNormSq (q.1 - q.2) / (4 * b) := by positivity
    rw [neg_div]; linarith
  have hGi : Integrable G (ν.prod ν) := Integrable.of_bound hGc.aestronglyMeasurable _
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hG0 q)]; exact hGb q)
  have hinner : ∀ y : Phase, ∫⁻ y', ENNReal.ofReal (G (y, y')) ∂ν ≤
      ENNReal.ofReal (M * (2 * Real.pi) ^ 6) := by
    intro y
    have hshift : Integrable (fun y' : Phase => G (y, y')) := by
      have := (integrable_gauss_shift hb4 y).const_mul ((Real.pi / b) ^ 3)
      refine this.congr (ae_of_all _ fun y' => ?_)
      simp only [hGdef]
      rw [phaseNormSq_sub_comm y']; ring_nf
    calc ∫⁻ y', ENNReal.ofReal (G (y, y')) ∂ν
        ≤ ∫⁻ y', ENNReal.ofReal (G (y, y')) ∂(ENNReal.ofReal M • volume) :=
          lintegral_mono' hνM le_rfl
      _ = ENNReal.ofReal M * ENNReal.ofReal (∫ y', G (y, y')) := by
          rw [lintegral_smul_measure, smul_eq_mul,
            ofReal_integral_eq_lintegral_ofReal hshift (ae_of_all _ fun _ => hG0 _)]
      _ = ENNReal.ofReal (M * (2 * Real.pi) ^ 6) := by
          rw [← ENNReal.ofReal_mul hM]
          congr 2
          have e : ∫ y', G (y, y') = (Real.pi / b) ^ 3 * (Real.pi / (1 / (4 * b))) ^ 3 := by
            rw [← integral_gauss_shift hb4 y, ← integral_const_mul]
            congr 1; ext y'
            simp only [hGdef]
            rw [phaseNormSq_sub_comm y']; ring_nf
          rw [e]; field_simp; ring
  have hlin : ∫⁻ q, ENNReal.ofReal (G q) ∂(ν.prod ν) ≤ ENNReal.ofReal (M * (2 * Real.pi) ^ 6) := by
    rw [lintegral_prod (fun q => ENNReal.ofReal (G q))
      (ENNReal.measurable_ofReal.comp hGc.measurable).aemeasurable]
    calc ∫⁻ y, ∫⁻ y', ENNReal.ofReal (G (y, y')) ∂ν ∂ν
        ≤ ∫⁻ _, ENNReal.ofReal (M * (2 * Real.pi) ^ 6) ∂ν := lintegral_mono fun y => hinner y
      _ = ENNReal.ofReal (M * (2 * Real.pi) ^ 6) * ν Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal (M * (2 * Real.pi) ^ 6) := by
          calc _ ≤ ENNReal.ofReal (M * (2 * Real.pi) ^ 6) * 1 := mul_le_mul' le_rfl hν1
            _ = _ := mul_one _
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlin
  exact hlin

/-- **Gaussian energy of a fluctuation**: with `A(ξ) = ∑_i e^{-i⟨ξ, x_i⟩} - N ν̂(ξ)`,
`∫ e^{-b|ξ|²} |A(ξ)|² dξ ≤ 2 ∑_{i,j} (π/b)³ e^{-|x_i - x_j|²/(4b)} + 2 N² M (2π)⁶`
(`|u - Nv|² ≤ 2|u|² + 2N²|v|²`, the Gaussian Fourier transform, `gauss_energy_measure`). -/
theorem gauss_energy_le {N : ℕ} (x : Fin N → Phase) (ν : Measure Phase) [IsFiniteMeasure ν]
    (hν1 : ν Set.univ ≤ 1) {M : ℝ} (hM : 0 ≤ M) (hνM : ν ≤ ENNReal.ofReal M • volume)
    {b : ℝ} (hb : 0 < b) :
    ∫ ξ : Phase, Real.exp (-b * phaseNormSq ξ) *
      ((∑ i, (Real.cos (phInner ξ (x i)) - ∫ y, Real.cos (phInner ξ y) ∂ν)) ^ 2 +
       (∑ i, (Real.sin (phInner ξ (x i)) - ∫ y, Real.sin (phInner ξ y) ∂ν)) ^ 2) ≤
    2 * ∑ i, ∑ j, (Real.pi / b) ^ 3 * Real.exp (-phaseNormSq (x i - x j) / (4 * b)) +
      2 * (N : ℝ) ^ 2 * (M * (2 * Real.pi) ^ 6) := by
  have hR0 : 0 ≤ 2 * ∑ i, ∑ j, (Real.pi / b) ^ 3 * Real.exp (-phaseNormSq (x i - x j) / (4 * b)) +
      2 * (N : ℝ) ^ 2 * (M * (2 * Real.pi) ^ 6) := by positivity
  set w : Phase → ℝ := fun ξ => Real.exp (-b * phaseNormSq ξ) with hwdef
  set Cm : Phase → ℝ := fun ξ => ∫ y, Real.cos (phInner ξ y) ∂ν with hCmdef
  set Sm : Phase → ℝ := fun ξ => ∫ y, Real.sin (phInner ξ y) ∂ν with hSmdef
  have hνr : ν.real Set.univ ≤ 1 := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1)
  have hCmb : ∀ ξ, |Cm ξ| ≤ 1 := fun ξ => by
    have := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
      (f := fun y => Real.cos (phInner ξ y)) (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)
    rw [Real.norm_eq_abs] at this
    exact this.trans (by linarith)
  have hSmb : ∀ ξ, |Sm ξ| ≤ 1 := fun ξ => by
    have := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
      (f := fun y => Real.sin (phInner ξ y)) (ae_of_all _ fun y => by simpa using Real.abs_sin_le_one _)
    rw [Real.norm_eq_abs] at this
    exact this.trans (by linarith)
  have hCmc : Continuous Cm := continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun ξ => (integrable_cos_phInner ν ξ).aestronglyMeasurable)
    (fun ξ => ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _) (integrable_const 1)
    (ae_of_all _ fun y => by unfold phInner; fun_prop)
  have hSmc : Continuous Sm := continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun ξ => (integrable_sin_phInner ν ξ).aestronglyMeasurable)
    (fun ξ => ae_of_all _ fun y => by simpa using Real.abs_sin_le_one _) (integrable_const 1)
    (ae_of_all _ fun y => by unfold phInner; fun_prop)
  have hpt : ∀ ξ, w ξ * ((∑ i, (Real.cos (phInner ξ (x i)) - Cm ξ)) ^ 2 +
       (∑ i, (Real.sin (phInner ξ (x i)) - Sm ξ)) ^ 2) ≤
      2 * ∑ i, ∑ j, w ξ * Real.cos (phInner ξ (x i - x j)) +
        2 * (N : ℝ) ^ 2 * (w ξ * (Cm ξ ^ 2 + Sm ξ ^ 2)) := by
    intro ξ
    have e1 : ∀ (c : Fin N → ℝ) (m : ℝ), ∑ i, (c i - m) = ∑ i, c i - N * m := fun c m => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have e2 : (∑ i, Real.cos (phInner ξ (x i))) ^ 2 + (∑ i, Real.sin (phInner ξ (x i))) ^ 2 =
        ∑ i, ∑ j, Real.cos (phInner ξ (x i - x j)) := by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [phInner_sub, Real.cos_sub]
    rw [e1, e1]
    simp_rw [← Finset.mul_sum]
    rw [← e2]
    have hw0 : 0 ≤ w ξ := (Real.exp_pos _).le
    set u := ∑ i, Real.cos (phInner ξ (x i))
    set u' := ∑ i, Real.sin (phInner ξ (x i))
    have key : (u - N * Cm ξ) ^ 2 + (u' - N * Sm ξ) ^ 2 ≤
        2 * (u ^ 2 + u' ^ 2) + 2 * (N : ℝ) ^ 2 * (Cm ξ ^ 2 + Sm ξ ^ 2) := by
      nlinarith [sq_nonneg (u + N * Cm ξ), sq_nonneg (u' + N * Sm ξ)]
    calc w ξ * ((u - N * Cm ξ) ^ 2 + (u' - N * Sm ξ) ^ 2)
        ≤ w ξ * (2 * (u ^ 2 + u' ^ 2) + 2 * (N : ℝ) ^ 2 * (Cm ξ ^ 2 + Sm ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left key hw0
      _ = _ := by ring
  have hi1 : ∀ i j, Integrable (fun ξ => w ξ * Real.cos (phInner ξ (x i - x j))) := fun i j =>
    integrable_gauss_phInner hb _
  have hi2 : Integrable (fun ξ => w ξ * (Cm ξ ^ 2 + Sm ξ ^ 2)) := by
    refine Integrable.mono' ((integrable_gauss_zero hb).mul_const 2)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_phaseNormSq)).mul
        ((hCmc.pow 2).add (hSmc.pow 2))).aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [abs_of_nonneg (by positivity)]
    have h1 := hCmb ξ; have h2 := hSmb ξ
    nlinarith [abs_nonneg (Cm ξ), abs_nonneg (Sm ξ), sq_abs (Cm ξ), sq_abs (Sm ξ)]
  have hi3 : Integrable (fun ξ => 2 * ∑ i, ∑ j, w ξ * Real.cos (phInner ξ (x i - x j)) +
      2 * (N : ℝ) ^ 2 * (w ξ * (Cm ξ ^ 2 + Sm ξ ^ 2))) :=
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi1 i j).const_mul 2).add
      (hi2.const_mul _)
  by_cases hf : Integrable (fun ξ => w ξ * ((∑ i, (Real.cos (phInner ξ (x i)) - Cm ξ)) ^ 2 +
       (∑ i, (Real.sin (phInner ξ (x i)) - Sm ξ)) ^ 2))
  swap
  · rw [integral_undef hf]; exact hR0
  refine (integral_mono hf hi3 hpt).trans ?_
  rw [integral_add ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      hi1 i j).const_mul 2) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi1 i j]
  simp_rw [integral_finsetSum _ fun j _ => hi1 _ j]
  simp only [hwdef, integral_gauss_phInner hb]
  have hE := gauss_energy_measure ν hν1 hM hνM hb
  gcongr

/-- The crude bound `|A(ξ)|² ≤ 8 N²` for a measure of mass `≤ 1`. -/
theorem trig_sum_sq_le {N : ℕ} (x : Fin N → Phase) (ν : Measure Phase) [IsFiniteMeasure ν]
    (hν1 : ν Set.univ ≤ 1) (ξ : Phase) :
    (∑ i, (Real.cos (phInner ξ (x i)) - ∫ y, Real.cos (phInner ξ y) ∂ν)) ^ 2 +
       (∑ i, (Real.sin (phInner ξ (x i)) - ∫ y, Real.sin (phInner ξ y) ∂ν)) ^ 2 ≤
      8 * (N : ℝ) ^ 2 := by
  have hνr : ν.real Set.univ ≤ 1 := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1)
  have hC : |∫ y, Real.cos (phInner ξ y) ∂ν| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
      (f := fun y => Real.cos (phInner ξ y)) (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)
    rw [Real.norm_eq_abs] at this; linarith
  have hS : |∫ y, Real.sin (phInner ξ y) ∂ν| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
      (f := fun y => Real.sin (phInner ξ y)) (ae_of_all _ fun y => by simpa using Real.abs_sin_le_one _)
    rw [Real.norm_eq_abs] at this; linarith
  have key : ∀ (c : Fin N → ℝ) (m : ℝ), (∀ i, |c i| ≤ 1) → |m| ≤ 1 →
      (∑ i, (c i - m)) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    intro c m hc hm
    have h1 : |∑ i, (c i - m)| ≤ 2 * N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |c i - m| ≤ ∑ _i : Fin N, (2 : ℝ) :=
            Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (by linarith [hc i])
        _ = 2 * N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have : (∑ i, (c i - m)) ^ 2 = |∑ i, (c i - m)| ^ 2 := (sq_abs _).symm
    rw [this]
    nlinarith [abs_nonneg (∑ i, (c i - m))]
  have h1 := key (fun i => Real.cos (phInner ξ (x i))) _ (fun i => Real.abs_cos_le_one _) hC
  have h2 := key (fun i => Real.sin (phInner ξ (x i))) _ (fun i => Real.abs_sin_le_one _) hS
  linarith

/-- `|Z^♯(t, ξ)|² = N⁻¹ |A(ξ)|²` with the marks `x_i = S_t z_i` and `ν = (S_t)_# (f_t dz)`. -/
theorem zSharp_sq_eq (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z : Config N) (ξ : Phase) :
    ‖zSharp f t Z ξ‖ ^ 2 = (N : ℝ)⁻¹ *
      ((∑ i, (Real.cos (phInner ξ (xShear (-t) (Z i))) -
          ∫ y, Real.cos (phInner ξ y) ∂((vlasovMeasure f t).map (xShear (-t))))) ^ 2 +
       (∑ i, (Real.sin (phInner ξ (xShear (-t) (Z i))) -
          ∫ y, Real.sin (phInner ξ y) ∂((vlasovMeasure f t).map (xShear (-t))))) ^ 2) := by
  have hS : Measurable (xShear (E := Pos) (-t)) := (measurePreserving_xShear (E := Pos) (-t)).measurable
  have ec : ∫ y, Real.cos (phInner ξ y) ∂((vlasovMeasure f t).map (xShear (-t))) =
      ∫ z, shearCos t ξ z ∂(vlasovMeasure f t) := by
    rw [integral_map hS.aemeasurable (by unfold phInner; fun_prop : Continuous _).aestronglyMeasurable]
    rfl
  have es : ∫ y, Real.sin (phInner ξ y) ∂((vlasovMeasure f t).map (xShear (-t))) =
      ∫ z, shearSin t ξ z ∂(vlasovMeasure f t) := by
    rw [integral_map hS.aemeasurable (by unfold phInner; fun_prop : Continuous _).aestronglyMeasurable]
    rfl
  rw [ec, es]
  unfold zSharp fluctPairing fluctSum
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.sub_im, Complex.mul_im, zero_mul, one_mul, sub_zero, zero_sub,
    zero_add, mul_zero]
  have hN : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
    exact Real.rpow_neg_one _
  have e1 : ∀ i, shearCos t ξ (Z i) = Real.cos (phInner ξ (xShear (-t) (Z i))) := fun i => rfl
  have e2 : ∀ i, shearSin t ξ (Z i) = Real.sin (phInner ξ (xShear (-t) (Z i))) := fun i => rfl
  simp only [e1, e2]
  rw [← hN]; ring

/-- The sheared Vlasov measure `(S_t)_# (f_t dz)` has mass `≤ 1` and is `≤ M dz` when
`f_t ≤ M` (`S_t` preserves Lebesgue measure). -/
theorem shear_measure_le {f : ℝ → Phase → ℝ} {t M : ℝ} [IsProbabilityMeasure (vlasovMeasure f t)]
    (hfM : ∀ z, f t z ≤ M) :
    ((vlasovMeasure f t).map (xShear (-t))) Set.univ ≤ 1 ∧
      (vlasovMeasure f t).map (xShear (-t)) ≤ ENNReal.ofReal M • volume := by
  have hmp := measurePreserving_xShear (E := Pos) (-t)
  have hS := hmp.measurable
  refine ⟨?_, ?_⟩
  · rw [Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.map_apply hS hs, vlasovMeasure, withDensity_apply _ (hS hs), smul_apply,
      smul_eq_mul]
    calc ∫⁻ z in xShear (-t) ⁻¹' s, ENNReal.ofReal (f t z)
        ≤ ∫⁻ _ in xShear (-t) ⁻¹' s, ENNReal.ofReal M :=
          setLIntegral_mono measurable_const fun z _ => ENNReal.ofReal_le_ofReal (hfM z)
      _ = ENNReal.ofReal M * volume s := by
          rw [setLIntegral_const, hmp.measure_preimage hs.nullMeasurableSet]

/-- The final arithmetic of `high_frequency_bound_aux`. -/
theorem hf_arith {e π3 Y E Nr r6 R6 I : ℝ} (he : 0 < e) (hπ : 0 < π3) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (hN : 0 < Nr) (hR6 : 0 < R6) (hr6 : r6 = R6⁻¹)
    (hI : I ≤ 2 * (π3 * R6 * E) + 2 * Nr ^ 2 * Y) :
    r6 * (e * (Nr⁻¹ * I)) ≤ 2 * e * (π3 + Y) * (Nr⁻¹ * E + Nr * r6) := by
  subst hr6
  have h1 : R6⁻¹ * (e * (Nr⁻¹ * I)) ≤ R6⁻¹ * (e * (Nr⁻¹ * (2 * (π3 * R6 * E) + 2 * Nr ^ 2 * Y))) := by
    gcongr
  have h2 : R6⁻¹ * (e * (Nr⁻¹ * (2 * (π3 * R6 * E) + 2 * Nr ^ 2 * Y))) =
      2 * e * π3 * (Nr⁻¹ * E) + 2 * e * Y * (Nr * R6⁻¹) := by
    field_simp
  have ha : 0 ≤ Nr⁻¹ * E := by positivity
  have hb : 0 ≤ Nr * R6⁻¹ := by positivity
  rw [h2] at h1
  nlinarith [mul_nonneg (mul_nonneg he.le hπ.le) hb, mul_nonneg (mul_nonneg he.le hY) ha]

/-- **High-frequency bound** (rev3 L2291-2300, R3.7.6; B.7.6), the statement of
`high_frequency_bound`. Proof: `1_{|ξ| ≤ 2R} ≤ e^{4 - |ξ|²/R²}`; `gauss_energy_le` with
`b = R^{-2}` and `ν = (S_t)_# f_t`, `f_t ≤ M` (`vp_bounds_long`: `f_t ≤ C W(φ_{0,t})`, `W` bounded);
the Gaussian sum by `gauss_sum_le_count` at radius `1/R ≤ 1/R_*`. -/
theorem high_frequency_bound_aux :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25),
      ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000), ∀ Cb : ℝ, ∃ C C' : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
        (∀ ζ : Phase, ((Finset.univ.filter (fun i : Fin N =>
            phaseNormSq (xShear (-t) (Z i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ) ≤ Cb) →
        ∀ R : ℝ, rStar β κ N ≤ R →
          (R ^ (-(6 : ℝ)) * ∫ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R},
              ‖zSharp f t Z ξ‖ ^ 2 ≤
            C * ((N : ℝ)⁻¹ * ∑ i, ∑ j, Real.exp (-(R ^ 2 *
                phaseNormSq (xShear (-t) (Z i) - xShear (-t) (Z j)) / 4)) +
              N * R ^ (-(6 : ℝ)))) ∧
          ((N : ℝ)⁻¹ * ∑ i, ∑ j, Real.exp (-(R ^ 2 *
              phaseNormSq (xShear (-t) (Z i) - xShear (-t) (Z j)) / 4)) ≤ C') := by
  intro ω hω T hT W n fin hfin β hβ κ hκ Cb
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨Cv, α, hCv⟩ := vp_bounds_long ω hω T hT W n fin hfin
  obtain ⟨CW, hCW⟩ := hfin.W_decay
  obtain ⟨K, hK0, hK⟩ := gauss_sum_le_count
  set M : ℝ := max Cv 0 * max CW 0 with hMdef
  have hM : 0 ≤ M := by positivity
  refine ⟨2 * Real.exp 4 * (Real.pi ^ 3 + M * (2 * Real.pi) ^ 6), Cb * K,
    fun f hf hf0 N hN t ht Z hZ R hR => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hRs1 : 1 ≤ rStar β κ N := (rStar_facts hβ hκ hN1).1
  have hR0 : 0 < R := by linarith
  set x : Fin N → Phase := fun i => xShear (-t) (Z i) with hxdef
  -- the Gaussian sum
  have hcount : ∀ ζ : Phase, ((Finset.univ.filter fun j => phaseNormSq (x j - ζ) < (1 / R) ^ 2).card : ℝ)
      ≤ Cb := by
    intro ζ
    refine le_trans ?_ (hZ ζ)
    have h1 : (1 / R) ^ 2 ≤ (rStar β κ N)⁻¹ ^ 2 := by
      rw [one_div]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hR) 2
    exact_mod_cast Finset.card_le_card (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hj h1)
  have hsum_i : ∀ i, ∑ j, Real.exp (-(R ^ 2 * phaseNormSq (x i - x j) / 4)) ≤ Cb * K := by
    intro i
    refine le_of_eq_of_le ?_ (hK x (by positivity : (0 : ℝ) < 1 / R) hcount i)
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; field_simp
  have hE0 : 0 ≤ ∑ i, ∑ j, Real.exp (-(R ^ 2 * phaseNormSq (x i - x j) / 4)) := by positivity
  have hconj2 : (N : ℝ)⁻¹ * ∑ i, ∑ j, Real.exp (-(R ^ 2 * phaseNormSq (x i - x j) / 4)) ≤ Cb * K := by
    have : ∑ i, ∑ j, Real.exp (-(R ^ 2 * phaseNormSq (x i - x j) / 4)) ≤ N * (Cb * K) := by
      calc _ ≤ ∑ _i : Fin N, Cb * K := Finset.sum_le_sum fun i _ => hsum_i i
        _ = N * (Cb * K) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_le_iff₀ hNr]; exact this
  refine ⟨?_, hconj2⟩
  -- the energy bound
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  have hB := hCv f hf hf0 φ hφ
  have htT : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfM : ∀ z, f t z ≤ M := by
    intro z
    have h1 := hB.f_le t htT z
    have hW := hCW (φ 0 t z)
    have hWp := hfin.W_pos (φ 0 t z)
    have hsq : 1 ≤ Real.sqrt (1 + ‖(φ 0 t z).2‖ ^ 2) := by
      rw [Real.one_le_sqrt]; nlinarith [norm_nonneg (φ 0 t z).2]
    have hpow : Real.sqrt (1 + ‖(φ 0 t z).2‖ ^ 2) ^ (-n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hsq (by linarith [hfin.n_gt])
    have hpow0 : 0 ≤ Real.sqrt (1 + ‖(φ 0 t z).2‖ ^ 2) ^ (-n) := by positivity
    have hWle : W (φ 0 t z) ≤ max CW 0 := by
      rcases le_or_gt CW 0 with hc | hc
      · nlinarith
      · rw [max_eq_left hc.le]; nlinarith
    calc f t z ≤ Cv * W (φ 0 t z) := h1
      _ ≤ max Cv 0 * W (φ 0 t z) := mul_le_mul_of_nonneg_right (le_max_left _ _) hWp.le
      _ ≤ M := mul_le_mul_of_nonneg_left hWle (le_max_right _ _)
  have : IsProbabilityMeasure (vlasovMeasure f t) :=
    isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 t
  set ν := (vlasovMeasure f t).map (xShear (-t)) with hνdef
  obtain ⟨hν1, hνM⟩ := shear_measure_le (t := t) hfM
  have hb : 0 < 1 / R ^ 2 := by positivity
  have hEn := gauss_energy_le x ν hν1 hM hνM hb
  set Q : Phase → ℝ := fun ξ =>
    (∑ i, (Real.cos (phInner ξ (x i)) - ∫ y, Real.cos (phInner ξ y) ∂ν)) ^ 2 +
       (∑ i, (Real.sin (phInner ξ (x i)) - ∫ y, Real.sin (phInner ξ y) ∂ν)) ^ 2 with hQdef
  have hzQ : ∀ ξ, ‖zSharp f t Z ξ‖ ^ 2 = (N : ℝ)⁻¹ * Q ξ := fun ξ => zSharp_sq_eq f t Z ξ
  have hQb : ∀ ξ, Q ξ ≤ 8 * (N : ℝ) ^ 2 := fun ξ => trig_sum_sq_le x ν hν1 ξ
  have hQ0 : ∀ ξ, 0 ≤ Q ξ := fun ξ => by rw [hQdef]; positivity
  have hμ : IsFiniteMeasure (vlasovMeasure f t) := inferInstance
  have hzc : Continuous (zSharp f t Z) := by
    rw [show zSharp f t Z = fun ξ => fluctFourier f t Z (vShear (-t) id ξ) from
      funext (zSharp_eq hμ Z)]
    refine (continuous_fluctFourier_freq hμ Z).comp ?_
    unfold vShear; fun_prop
  set w : Phase → ℝ := fun ξ => Real.exp (-(1 / R ^ 2) * phaseNormSq ξ) with hwdef
  have hwi : Integrable w := integrable_gauss_zero hb
  have hw0 : ∀ ξ, 0 ≤ w ξ := fun ξ => (Real.exp_pos _).le
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul continuous_phaseNormSq)
  have hFi : Integrable (fun ξ => Real.exp 4 * (w ξ * ‖zSharp f t Z ξ‖ ^ 2)) := by
    refine Integrable.const_mul (Integrable.mono' (hwi.mul_const ((N : ℝ)⁻¹ * (8 * (N : ℝ) ^ 2)))
      (hwc.mul (hzc.norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)) _
    have := hw0 ξ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hzQ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQb ξ) (by positivity))
      (by positivity)
  have hS1 : ∫ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R}, ‖zSharp f t Z ξ‖ ^ 2 ≤
      Real.exp 4 * ((N : ℝ)⁻¹ * ∫ ξ, w ξ * Q ξ) := by
    have hmS : MeasurableSet {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R} :=
      measurableSet_le (Real.continuous_sqrt.comp continuous_phaseNormSq).measurable
        measurable_const
    have hge : ∀ ξ ∈ {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R},
        ‖zSharp f t Z ξ‖ ^ 2 ≤ Real.exp 4 * (w ξ * ‖zSharp f t Z ξ‖ ^ 2) := by
      intro ξ hξ
      simp only [Set.mem_ofPred_eq] at hξ
      have hp0 := phaseNormSq_nonneg ξ
      have hp : phaseNormSq ξ ≤ 4 * R ^ 2 := by
        have h1 := Real.sq_sqrt hp0
        have h2 := Real.sqrt_nonneg (phaseNormSq ξ)
        nlinarith
      have h1 : 1 ≤ Real.exp 4 * w ξ := by
        rw [hwdef]; simp only
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have : 1 / R ^ 2 * phaseNormSq ξ ≤ 4 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
        linarith
      have h2 := sq_nonneg ‖zSharp f t Z ξ‖
      nlinarith
    calc ∫ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R}, ‖zSharp f t Z ξ‖ ^ 2
        ≤ ∫ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R},
            Real.exp 4 * (w ξ * ‖zSharp f t Z ξ‖ ^ 2) := by
          refine setIntegral_mono_on (hFi.integrableOn.mono' ?_ ?_) hFi.integrableOn hmS ?_
          · exact (hzc.norm.pow 2).aestronglyMeasurable
          · refine (ae_restrict_iff' hmS).2 (ae_of_all _ fun ξ hξ => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact hge ξ hξ
          · intro ξ hξ
            exact hge ξ hξ
      _ ≤ ∫ ξ, Real.exp 4 * (w ξ * ‖zSharp f t Z ξ‖ ^ 2) :=
          setIntegral_le_integral hFi (ae_of_all _ fun ξ => by positivity)
      _ = Real.exp 4 * ((N : ℝ)⁻¹ * ∫ ξ, w ξ * Q ξ) := by
          rw [integral_const_mul]
          congr 1
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          simp only
          rw [hzQ]; ring
  have hX : ∑ i, ∑ j, (Real.pi / (1 / R ^ 2)) ^ 3 *
      Real.exp (-phaseNormSq (x i - x j) / (4 * (1 / R ^ 2))) =
      Real.pi ^ 3 * R ^ 6 * ∑ i, ∑ j, Real.exp (-(R ^ 2 * phaseNormSq (x i - x j) / 4)) := by
    have e1 : (Real.pi / (1 / R ^ 2)) ^ 3 = Real.pi ^ 3 * R ^ 6 := by field_simp
    have e2 : ∀ p : ℝ, -p / (4 * (1 / R ^ 2)) = -(R ^ 2 * p / 4) := fun p => by
      field_simp
    simp_rw [e1, e2, Finset.mul_sum]
  rw [hX] at hEn
  have hr6 : R ^ (-(6 : ℝ)) = (R ^ 6)⁻¹ := by
    rw [Real.rpow_neg hR0.le]; norm_cast
  refine (mul_le_mul_of_nonneg_left hS1 (by rw [hr6]; positivity)).trans ?_
  exact hf_arith (Real.exp_pos 4) (by positivity) (mul_nonneg hM (by positivity)) hE0 hNr
    (by positivity) hr6 hEn

end HighFreqGauss

end CoulombCutoff
