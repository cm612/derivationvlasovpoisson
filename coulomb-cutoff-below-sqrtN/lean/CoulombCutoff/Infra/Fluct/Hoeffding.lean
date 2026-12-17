module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic

/-!
# Hoeffding's inequality for bounded independent sums (infrastructure I7)

Realises the use of Hoeffding's inequality in rev3 §7 (L2271-2281: "Hoeffding's inequality for
the initial sample", applied to the real and imaginary parts of the Fourier pairings); node
B.I7.6.

Lean form: statements in terms of Mathlib's `HasSubgaussianMGF`, `iIndepFun`
(`ProbabilityTheory.measure_sum_ge_le_of_iIndepFun`,
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`): for independent real random variables
`X_i ∈ [a_i, b_i]` almost surely,
`P(∑ (X_i - E X_i) ≥ ε) ≤ exp(-2 ε² / ∑ (b_i - a_i)²)`, and the two-sided version
`P(|∑ (X_i - E X_i)| ≥ ε) ≤ 2 exp(-2 ε² / ∑ (b_i - a_i)²)`.

Differs from the paper: the paper uses the inequality without stating it; the scalar version is
the one used (the pairings are complex numbers, treated through real and imaginary parts).
The denominator is `∑ (b_i - a_i)² > 0` by hypothesis (no division by zero).

Main declarations: `hoeffding_sum`, `hoeffding_sum_abs`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory

/-- **Hoeffding's inequality** (one-sided; rev3 L2271-2281, B.I7.6): for independent
`X_i ∈ [a_i, b_i]` a.s. on a finite index set with `∑ (b_i - a_i)² > 0`,
`P(ε ≤ ∑ (X_i - E X_i)) ≤ exp(-2 ε² / ∑ (b_i - a_i)²)` for `ε ≥ 0`. -/
theorem hoeffding_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {a b : ι → ℝ} (hX : iIndepFun X P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P) (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    (hpos : 0 < ∑ i ∈ s, (b i - a i) ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)} ≤
      Real.exp (-(2 * ε ^ 2) / ∑ i ∈ s, (b i - a i) ^ 2) := by
  sorry

/-- **Hoeffding's inequality** (two-sided; rev3 L2271-2281, B.I7.6):
`P(ε ≤ |∑ (X_i - E X_i)|) ≤ 2 exp(-2 ε² / ∑ (b_i - a_i)²)`. -/
theorem hoeffding_sum_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {a b : ι → ℝ} (hX : iIndepFun X P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P) (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    (hpos : 0 < ∑ i ∈ s, (b i - a i) ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)|} ≤
      2 * Real.exp (-(2 * ε ^ 2) / ∑ i ∈ s, (b i - a i) ^ 2) := by
  sorry

end CoulombCutoff
