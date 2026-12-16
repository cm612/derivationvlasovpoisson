module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Moment inequalities for sums and suprema of independent variables

Deep inputs of the Giné--Latała--Zinn route to `eq:glz` of rev4 (R4.3.2; node A.I6.4), not stated
in the paper itself: (1) the Rosenthal--Pinelis inequality with the sharp `q`-dependence
`√q`, `q` and (2) the moment form of Talagrand's (Bousquet's) inequality for suprema of empirical
processes. Both have absolute constants and are quoted from the literature; they are separate
proof nodes (proofs `sorry`).
All quantities are in `ℝ≥0∞`, so that infinite norms make the statements trivial.
Main declarations: `rosenthal_pinelis_moment`, `talagrand_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

/-- Rosenthal--Pinelis inequality with sharp `q`-dependence: for independent centred real
random variables `ξ_i` and `q ≥ 2`,
`‖∑ ξ_i‖_q ≤ C (√q (∑ E ξ_i²)^{1/2} + q ‖max_i |ξ_i|‖_q)` with `C` absolute.
Sources: Pinelis, Ann. Probab. 22 (1994), Thm 4.1; Latała, Ann. Probab. 25 (1997), Thm 2;
Johnson--Schechtman--Zinn, Ann. Probab. 13 (1985). (If some `ξ_i ∉ L^q` the right side is `∞`.) -/
theorem rosenthal_pinelis_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (ξ : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (ξ i)) (_ : iIndepFun ξ P)
      (_ : ∀ i, (∫ ω, ξ i ω ∂P) = 0) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal q * eLpNorm (fun ω => ⨆ i, ‖ξ i ω‖ₑ) (ENNReal.ofReal q) P) := by
  sorry

/-- Moment form of Talagrand's concentration inequality (Klein--Rio, Bousquet; Giné--Latała--Zinn
2000, Thm 3.1; Boucheron--Lugosi--Massart 2013, Thm 12.5 with Thm 15.5): for independent `Y_j`,
a countable class `f_k` of measurable functions centred at each `Y_j`, `Z = sup_k |∑_j f_k(Y_j)|`,
`q ≥ 2`: `‖Z‖_q ≤ C (E Z + √q σ + q ‖max_j sup_k |f_k(Y_j)|‖_q)`, `σ² = sup_k ∑_j E f_k(Y_j)²`,
`C` absolute. (If the max term is infinite the bound is trivial; if finite, all `f_k(Y_j) ∈ L^q`.) -/
theorem talagrand_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Type u) [MeasurableSpace S] (N : ℕ) (Y : Fin N → Ω → S) (_ : ∀ j, Measurable (Y j))
      (_ : iIndepFun Y P) (K : Type) [Countable K] (f : K → S → ℝ) (_ : ∀ k, Measurable (f k))
      (_ : ∀ k j, (∫ ω, f k (Y j ω) ∂P) = 0) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun ω => ⨆ k, ‖∑ j, f k (Y j ω)‖ₑ) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal C *
          (∫⁻ ω, ⨆ k, ‖∑ j, f k (Y j ω)‖ₑ ∂P +
            ENNReal.ofReal (Real.sqrt q) *
              (⨆ k, ∑ j, ∫⁻ ω, ‖f k (Y j ω)‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal q *
              eLpNorm (fun ω => ⨆ j, ⨆ k, ‖f k (Y j ω)‖ₑ) (ENNReal.ofReal q) P) := by
  sorry

end CoulombCutoff
