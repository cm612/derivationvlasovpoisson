module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Bernstein's inequality for bounded nonnegative variables

Realises the Bernstein inequality used in rev4 §3.1 (R4.3.1, node A.I6.1): "a sum of independent
non-negative variables bounded by `b`, with total mean `u`, is `O_A(u + p b)` with parameter `A`".
Lean form: for independent `[0, b]`-valued `X i` with total mean `u`, the sum exceeds
`2 (u + t b)` with probability at most `e^{-t}` (from `E e^{X/b} ≤ exp((e-1) E X / b)` and
Chernoff, `e - 1 < 2`). The paper's parameter-`A` form is the corollary with `t = A p`.
Differs from the paper: the implicit constant is the explicit `2`.

Main declarations: `bernstein_sum_le`, `bernstein_sum_le_param`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory

/-- Bernstein for independent `[0, b]`-valued variables (R4.3.1, A.I6.1):
`P(∑ Xᵢ ≥ 2 (∑ E Xᵢ + t b)) ≤ e^{-t}` for every `t ≥ 0`. -/
theorem bernstein_sum_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) b) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | 2 * (∑ i, ∫ ω', X i ω' ∂P + t * b) ≤ ∑ i, X i ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  sorry

/-- Parameter form of Bernstein (R4.3.1, A.I6.1): with `t = A p`, the sum is at most
`2 (u + A p b)` outside an event of probability `≤ e^{-A p}` ("`O_A(u + p b)` with parameter `A`"). -/
theorem bernstein_sum_le_param {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) b) (A p : ℝ) (hA : 0 ≤ A) (hp : 0 ≤ p) :
    P {ω | 2 * (∑ i, ∫ ω', X i ω' ∂P + A * p * b) ≤ ∑ i, X i ω} ≤
      ENNReal.ofReal (Real.exp (-(A * p))) :=
  bernstein_sum_le P X b hb hmeas hindep hbound (A * p) (mul_nonneg hA hp)

end CoulombCutoff
