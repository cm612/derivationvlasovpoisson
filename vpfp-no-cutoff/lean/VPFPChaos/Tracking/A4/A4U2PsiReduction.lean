module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A4 support: the Cauchy–Schwarz step of the second `U` branch

The paper's proof of `‖G(s)‖ ≤ C a⁻² / √(ν (t - s))` uses the time-weighted
identity with `ψ(r) = (r-s)(t-r)/(t-s)`:
`|G(s)| ≤ (2/h) ∫_s^t |G(r)| dr + C₀ ∫_s^t ψ(r) |G(r)| dr`,
together with the pointwise energy identity `2 ν ∫_s^t |G(r)|² dr ≤ L²`.
This file formalises the resulting purely real-analytic implication: using
`0 ≤ ψ ≤ h/4` and the Cauchy–Schwarz inequality on `(s,t)`, one obtains
`|G(s)| ≤ (√2 + C₀ T² / (4 √2)) L / √(ν h)` whenever `h ≤ T`.

The analytic content is independent of the flow; the two displayed identities are
the remaining Dynkin/backward-equation inputs to the second branch.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open MeasureTheory Set
open scoped NNReal ENNReal

/-- Cauchy–Schwarz for an interval integral: `(∫_0^h A)² ≤ h ∫_0^h A²`. -/
lemma trkA4_interval_sq_integral_le {h : ℝ} (hh : 0 < h) {A : ℝ → ℝ}
    (hA : IntervalIntegrable A volume 0 h)
    (hA2 : IntervalIntegrable (fun r => A r ^ 2) volume 0 h) :
    (∫ r in (0 : ℝ)..h, A r) ^ 2 ≤ h * ∫ r in (0 : ℝ)..h, A r ^ 2 := by
  let I1 : ℝ := ∫ r in (0 : ℝ)..h, A r
  let I2 : ℝ := ∫ r in (0 : ℝ)..h, A r ^ 2
  let lam : ℝ := -(I1 / h)
  have hsquare : (fun r : ℝ => (A r + lam) ^ 2) =
      fun r : ℝ => A r ^ 2 + (2 * lam) * A r + lam ^ 2 := by
    funext r; ring
  have hsquare_int : IntervalIntegrable (fun r : ℝ => (A r + lam) ^ 2) volume 0 h := by
    rw [hsquare]
    exact (hA2.add (hA.const_mul (2 * lam))).add intervalIntegrable_const
  have hnonneg : 0 ≤ ∫ r in (0 : ℝ)..h, (A r + lam) ^ 2 :=
    intervalIntegral.integral_nonneg hh.le (fun r _ => sq_nonneg _)
  have heq : (∫ r in (0 : ℝ)..h, (A r + lam) ^ 2) =
      I2 + 2 * lam * I1 + lam ^ 2 * h := by
    rw [hsquare]
    have h1 : IntervalIntegrable (fun r : ℝ => A r ^ 2 + (2 * lam) * A r) volume 0 h :=
      hA2.add (hA.const_mul (2 * lam))
    rw [intervalIntegral.integral_add h1 intervalIntegrable_const]
    rw [intervalIntegral.integral_add hA2 (hA.const_mul (2 * lam))]
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_const]
    simp only [I1, I2, smul_eq_mul]
    ring
  rw [heq] at hnonneg
  have hcalc : I2 + 2 * lam * I1 + lam ^ 2 * h = I2 - I1 ^ 2 / h := by
    dsimp [lam]
    field_simp [hh.ne']
    ring
  rw [hcalc] at hnonneg
  have hle : I1 ^ 2 / h ≤ I2 := by linarith
  rw [div_le_iff₀ hh] at hle
  simpa [mul_comm] using hle

/-- Time-weighted Cauchy–Schwarz estimate for the second `U` branch:
if `|G0| ≤ (2/h) ∫ A + C₀ ∫ ψ A` with `ψ(r) = r(h-r)/h` and
`2 ν ∫ A² ≤ L²`, then `|G0| ≤ (√2 + C₀ T²/(4√2)) L / √(ν h)`. -/
lemma trkA4_psi_energy_bound {C₀ T h ν L G0 : ℝ} (hC₀ : 0 ≤ C₀) (hh : 0 < h)
    (hhT : h ≤ T) (hν : 0 < ν) (hL : 0 ≤ L) {A : ℝ → ℝ}
    (hA : IntervalIntegrable A volume 0 h)
    (hA2 : IntervalIntegrable (fun r => A r ^ 2) volume 0 h)
    (hAnn : ∀ r ∈ Icc (0 : ℝ) h, 0 ≤ A r)
    (hpsi : |G0| ≤ (2 / h) * (∫ r in (0 : ℝ)..h, A r) +
      C₀ * (∫ r in (0 : ℝ)..h, ((r * (h - r)) / h) * A r))
    (hen : 2 * ν * (∫ r in (0 : ℝ)..h, A r ^ 2) ≤ L ^ 2) :
    |G0| ≤ (Real.sqrt 2 + C₀ * T ^ 2 / (4 * Real.sqrt 2)) * L /
      Real.sqrt (ν * h) := by
  let I1 : ℝ := ∫ r in (0 : ℝ)..h, A r
  let I2 : ℝ := ∫ r in (0 : ℝ)..h, A r ^ 2
  have hI1_nn : 0 ≤ I1 := by
    dsimp [I1]
    refine intervalIntegral.integral_nonneg hh.le (fun r hr => ?_)
    exact hAnn r hr
  have hI2_nn : 0 ≤ I2 := by
    dsimp [I2]
    exact intervalIntegral.integral_nonneg hh.le (fun r _ => sq_nonneg (A r))
  -- `ψ(r) ≤ h/4` on `(0,h)`
  have hpsi_le : (∫ r in (0 : ℝ)..h, ((r * (h - r)) / h) * A r) ≤
      (h / 4) * I1 := by
    have hcont : ContinuousOn (fun r : ℝ => (r * (h - r)) / h) (uIcc 0 h) := by
      fun_prop
    have hint_l : IntervalIntegrable
        (fun r : ℝ => ((r * (h - r)) / h) * A r) volume 0 h :=
      hA.continuousOn_mul hcont
    have hint_r : IntervalIntegrable (fun r : ℝ => (h / 4) * A r) volume 0 h :=
      hA.const_mul (h / 4)
    have hmono : (∫ r in (0 : ℝ)..h, ((r * (h - r)) / h) * A r) ≤
        ∫ r in (0 : ℝ)..h, (h / 4) * A r := by
      refine intervalIntegral.integral_mono_on hh.le hint_l hint_r ?_
      intro r hr
      have hr0 : 0 ≤ r := hr.1
      have hrh : 0 ≤ h - r := by linarith [hr.2]
      have hA_r : 0 ≤ A r := hAnn r hr
      have hfrac : (r * (h - r)) / h ≤ h / 4 := by
        rw [div_le_div_iff₀ hh (by norm_num : (0 : ℝ) < 4)]
        nlinarith [sq_nonneg (r - h / 2)]
      exact mul_le_mul_of_nonneg_right hfrac hA_r
    rw [intervalIntegral.integral_const_mul] at hmono
    simpa [I1] using hmono
  -- Cauchy–Schwarz: `I1² ≤ h I2`
  have hCS : I1 ^ 2 ≤ h * I2 := by
    dsimp [I1, I2]
    exact trkA4_interval_sq_integral_le hh hA hA2
  -- `I2 ≤ L²/(2ν)` and hence `I1 ≤ √h L / √(2ν)`
  have hI2_le : I2 ≤ L ^ 2 / (2 * ν) := by
    have h2ν : 0 < 2 * ν := by positivity
    rw [le_div_iff₀' h2ν]
    nlinarith [hen]
  have hI1_sq : I1 ^ 2 ≤ h * (L ^ 2 / (2 * ν)) := by
    exact hCS.trans (mul_le_mul_of_nonneg_left hI2_le hh.le)
  have hI1_le : I1 ≤ Real.sqrt (h * (L ^ 2 / (2 * ν))) := by
    rw [← Real.sqrt_sq hI1_nn]
    exact Real.sqrt_le_sqrt hI1_sq
  have hsqrt_eq : Real.sqrt (h * (L ^ 2 / (2 * ν))) =
      Real.sqrt h * L / Real.sqrt (2 * ν) := by
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    have h2ν : 0 < 2 * ν := by positivity
    rw [show h * (L ^ 2 / (2 * ν)) = h * L ^ 2 / (2 * ν) by ring]
    rw [Real.sqrt_div (mul_nonneg hh.le hL2) (2 * ν)]
    rw [Real.sqrt_mul hh.le]
    rw [Real.sqrt_sq hL]
  have hI1_le' : I1 ≤ Real.sqrt h * L / Real.sqrt (2 * ν) := by
    rwa [hsqrt_eq] at hI1_le
  -- combine the two terms of the ψ estimate
  have hG_le : |G0| ≤ (2 / h + C₀ * (h / 4)) * I1 := by
    have hC₀nn : 0 ≤ C₀ := hC₀
    have hcoef : 2 / h + C₀ * (h / 4) = 2 / h + C₀ * (h / 4) := rfl
    calc |G0| ≤ (2 / h) * I1 + C₀ * ((h / 4) * I1) := by
          refine hpsi.trans ?_
          have := mul_le_mul_of_nonneg_left hpsi_le hC₀
          linarith
      _ = (2 / h + C₀ * (h / 4)) * I1 := by ring
  have hcoef_nn : 0 ≤ 2 / h + C₀ * (h / 4) := by positivity
  have hG_le' : |G0| ≤ (2 / h + C₀ * (h / 4)) *
      (Real.sqrt h * L / Real.sqrt (2 * ν)) := by
    calc |G0| ≤ (2 / h + C₀ * (h / 4)) * I1 := hG_le
      _ ≤ (2 / h + C₀ * (h / 4)) * (Real.sqrt h * L / Real.sqrt (2 * ν)) :=
          mul_le_mul_of_nonneg_left hI1_le' hcoef_nn
  -- final algebra
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtνh : 0 < Real.sqrt (ν * h) := Real.sqrt_pos.mpr (mul_pos hν hh)
  have hsqrt2ν : Real.sqrt (2 * ν) = Real.sqrt 2 * Real.sqrt ν := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrtν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hsqrt_h_nn : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have hcoef_eq : (2 / h + C₀ * (h / 4)) * (Real.sqrt h * L / Real.sqrt (2 * ν)) =
      (Real.sqrt 2 + C₀ * h ^ 2 / (4 * Real.sqrt 2)) * L / Real.sqrt (ν * h) := by
    rw [hsqrt2ν]
    have hne : Real.sqrt ν ≠ 0 := hsqrtν.ne'
    have hhne : h ≠ 0 := hh.ne'
    have hs2 : Real.sqrt 2 ≠ 0 := hsqrt2pos.ne'
    have hsqrth2 : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hh.le
    have hsqrtν2 : (Real.sqrt ν) ^ 2 = ν := Real.sq_sqrt hν.le
    have hsqrtνh_eq : Real.sqrt (ν * h) = Real.sqrt ν * Real.sqrt h :=
      Real.sqrt_mul hν.le h
    rw [hsqrtνh_eq]
    field_simp [hhne, hne, hs2, (Real.sqrt_pos.mpr hh).ne']
    rw [hsqrth2]
    have hs2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hs2sq]
    ring
  have hfinal_eq : (Real.sqrt 2 + C₀ * h ^ 2 / (4 * Real.sqrt 2)) * L /
        Real.sqrt (ν * h) ≤
      (Real.sqrt 2 + C₀ * T ^ 2 / (4 * Real.sqrt 2)) * L / Real.sqrt (ν * h) := by
    have hhT2 : h ^ 2 ≤ T ^ 2 := by
      have hTnn : 0 ≤ T := hh.le.trans hhT
      nlinarith [sq_nonneg (T - h)]
    have hcoef_le : Real.sqrt 2 + C₀ * h ^ 2 / (4 * Real.sqrt 2) ≤
        Real.sqrt 2 + C₀ * T ^ 2 / (4 * Real.sqrt 2) := by
      have hden : 0 < 4 * Real.sqrt 2 := by positivity
      have := mul_le_mul_of_nonneg_left hhT2 hC₀
      have hdiv : C₀ * h ^ 2 / (4 * Real.sqrt 2) ≤ C₀ * T ^ 2 / (4 * Real.sqrt 2) := by
        exact div_le_div_of_nonneg_right this hden.le
      linarith
    have hcoefnn : 0 ≤ Real.sqrt 2 + C₀ * h ^ 2 / (4 * Real.sqrt 2) := by positivity
    have hLn : 0 ≤ L := hL
    have hmul : (Real.sqrt 2 + C₀ * h ^ 2 / (4 * Real.sqrt 2)) * L ≤
        (Real.sqrt 2 + C₀ * T ^ 2 / (4 * Real.sqrt 2)) * L :=
      mul_le_mul_of_nonneg_right hcoef_le hLn
    exact div_le_div_of_nonneg_right hmul hsqrtνh.le
  calc |G0| ≤ (2 / h + C₀ * (h / 4)) *
        (Real.sqrt h * L / Real.sqrt (2 * ν)) := hG_le'
    _ = (Real.sqrt 2 + C₀ * h ^ 2 / (4 * Real.sqrt 2)) * L /
          Real.sqrt (ν * h) := hcoef_eq
    _ ≤ (Real.sqrt 2 + C₀ * T ^ 2 / (4 * Real.sqrt 2)) * L /
          Real.sqrt (ν * h) := hfinal_eq

end VPFPChaos.Tracking.A4
