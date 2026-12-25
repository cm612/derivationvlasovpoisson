module

public import RieszChaos.ProofsB.VarSup.Series
public import RieszChaos.ProofsB.VarSup.Powers

/-! # The kernel majorant for terms of degree at least two -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

noncomputable def varSupMajorant {X : Type} [MeasurableSpace X] (μ : Measure X)
    (P : X → X → ℝ≥0∞) (D : ℝ≥0∞) (x z : X) : ℝ≥0∞ :=
  ∑' n : ℕ, ((n:ℝ≥0∞)+3)*D^(n+2)*varSupPower μ P (n+1) x z

theorem varSupMajorant_meas {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (P : X → X → ℝ≥0∞)
    (hp : Measurable (Function.uncurry P)) (D : ℝ≥0∞) :
    Measurable (Function.uncurry (varSupMajorant μ P D)) := by
  change Measurable (fun p : X × X =>
    ∑' n : ℕ, ((n:ℝ≥0∞)+3)*D^(n+2)*varSupPower μ P (n+1) p.1 p.2)
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  exact Measurable.iSup fun n => Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (varSupPower_meas μ P hp (k+1))

private theorem varSup_majorant_nat (n : ℕ) : n+3 ≤ 3*2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      omega

/-- The Schur bound propagates the finite square moment of the second kernel power
to the majorant of the entire remainder series. -/
theorem varSupMajorant_finite {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (P : X → X → ℝ≥0∞)
    (hp : Measurable (Function.uncurry P)) (hs : ∀ x y, P x y = P y x)
    (R : ℝ≥0∞) (hr : ∀ x, (∫⁻ y, P x y ∂μ) ≤ R)
    (D : ℝ≥0∞) (hD : D < ⊤) (hsmall : 2*D*R ≤ 1/2)
    (hsq : (∫⁻ p : X × X, varSupSquare μ P p.1 p.2 ^ 2 ∂μ.prod μ) < ⊤) :
    (∫⁻ p : X × X, varSupMajorant μ P D p.1 p.2 ^ 2 ∂μ.prod μ) < ⊤ := by
  let W := ∫⁻ p : X × X, varSupSquare μ P p.1 p.2 ^ 2 ∂μ.prod μ
  let F (n : ℕ) (p : X × X) := ((n:ℝ≥0∞)+3)*D^(n+2)*varSupPower μ P (n+1) p.1 p.2
  have hm (n : ℕ) : Measurable (F n) :=
    measurable_const.mul (varSupPower_meas μ P hp (n+1))
  have hcoef : (3*D^2 : ℝ≥0∞)^2 < ⊤ :=
    ENNReal.pow_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top hD))
  have hsmall₂ : (2*D*R)^2 ≤ (1/4 : ℝ≥0∞) := by
    calc
      _ ≤ (1/2 : ℝ≥0∞)^2 := pow_le_pow_left hsmall 2
      _ = _ := by rw [one_div, ← ENNReal.inv_pow, show (2:ℝ≥0∞)^2 = 4 by norm_num, one_div]
  change (∫⁻ p : X × X, (∑' n : ℕ, F n p)^2 ∂μ.prod μ) < ⊤
  refine varSup_series (μ.prod μ) F hm ((3*D^2)^2 * W) (ENNReal.mul_lt_top hcoef hsq) ?_
  intro n
  have hn : (n:ℝ≥0∞)+3 ≤ 3*2^n := by exact_mod_cast varSup_majorant_nat n
  let c := (3:ℝ≥0∞)*D^2*(2*D)^n
  have hc : ((n:ℝ≥0∞)+3)*D^(n+2) ≤ c := by
    calc
      _ ≤ (3*2^n)*D^(n+2) := mul_le_mul_left hn _
      _ = c := by unfold c; rw [pow_add, mul_pow]; ring
  have hpow := varSupPower_meas μ P hp (n+1)
  calc
    _ ≤ ∫⁻ p : X × X, c^2 * varSupPower μ P (n+1) p.1 p.2 ^ 2 ∂μ.prod μ := by
      apply lintegral_mono
      intro p
      exact (pow_le_pow_left (mul_le_mul_left hc (varSupPower μ P (n+1) p.1 p.2)) 2).trans_eq
        (mul_pow c (varSupPower μ P (n+1) p.1 p.2) 2)
    _ = c^2 * (∫⁻ p : X × X, varSupPower μ P (n+1) p.1 p.2 ^ 2 ∂μ.prod μ) :=
      lintegral_const_mul _ (hpow.pow_const 2)
    _ ≤ c^2*((R^2)^n*W) := mul_le_mul_right (varSupPower_bound μ P hp hs R hr n) _
    _ = ((2*D*R)^2)^n*((3*D^2)^2*W) := by
      unfold c
      rw [mul_pow, pow_right_comm (2*D), mul_pow (2*D), mul_pow ((2*D)^2)]
      ring
    _ ≤ _ := mul_le_mul_left (pow_le_pow_left hsmall₂ n) _

end RieszChaos.ProofsB
