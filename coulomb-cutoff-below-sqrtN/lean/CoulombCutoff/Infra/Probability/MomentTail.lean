module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Markov's inequality for moments

Realises "we take `q = 2Ap` and apply Markov's inequality" (rev4 §3.1, after `eq:glz`; node
A.I6.3, E8): `P(|X| ≥ u) ≤ (‖X‖_q / u)^q`. Lean form in `ℝ≥0∞` with `eLpNorm`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal NNReal

/-- Markov for the `q`-th moment (A.I6.3): `P(|X| ≥ u) ≤ (‖X‖_{L^q(P)} / u)^q`, `q > 0`, `u > 0`. -/
theorem measure_ge_le_eLpNorm_div {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (hX : AEStronglyMeasurable X P) (q u : ℝ≥0) (hq : 0 < q) (hu : 0 < u) :
    P {ω | (u : ℝ≥0∞) ≤ ‖X ω‖ₑ} ≤ (eLpNorm X q P / u) ^ (q : ℝ) := by
  have h := MeasureTheory.mul_meas_ge_le_pow_eLpNorm' P (p := (q : ℝ≥0∞)) (by simpa using hq.ne')
    ENNReal.coe_ne_top (f := X) (u : ℝ≥0∞)
  simp only [ENNReal.coe_toReal] at h
  rw [ENNReal.div_rpow_of_nonneg _ _ q.coe_nonneg, ENNReal.le_div_iff_mul_le]
  · rw [mul_comm]; exact h
  · left; simp [hu.ne']
  · left; simp

end CoulombCutoff
