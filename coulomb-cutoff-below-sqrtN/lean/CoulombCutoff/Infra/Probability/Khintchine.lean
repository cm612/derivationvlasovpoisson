module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Khintchine's inequality

Auxiliary for the GLZ route (A.I6.7, E8; only if the route chosen for A.I6.4 needs symmetrisation):
for independent Rademacher signs `ε_i` and real `a_i`, `‖∑ a_i ε_i‖_q ≤ √q (∑ a_i²)^{1/2}`, `q ≥ 2`.
Not stated in the paper; the constant `√q` is the standard (non-sharp) subgaussian one.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory

/-- Khintchine (A.I6.7): `‖∑ a_i ε_i‖_{L^q} ≤ √q ‖a‖₂` for independent fair signs, `q ≥ 2`. -/
theorem khintchine_rademacher {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (ε : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P) (hsign : ∀ i, ∀ᵐ ω ∂P, ε i ω = 1 ∨ ε i ω = -1)
    (hfair : ∀ i, P.real {ω | ε i ω = 1} = 1 / 2) (a : Fin n → ℝ) (q : ℝ) (hq : 2 ≤ q) :
    eLpNorm (fun ω => ∑ i, a i * ε i ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (Real.sqrt q * Real.sqrt (∑ i, a i ^ 2)) := by
  sorry

end CoulombCutoff
