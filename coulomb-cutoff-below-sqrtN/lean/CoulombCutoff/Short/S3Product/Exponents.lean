module

public import CoulombCutoff.Short.S3Product.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponent bookkeeping of rev4 §3

Realises the numerology used in §3 (node A.S3.7; Q15): with `ε = N^{-51/100}`, `p = N^{7/50}`,
`M = N^{1/50}`, `b = N^{-1/4}`:
`p³ M² = N^{0.46} = o(ε⁻¹ = N^{0.51})` (rev4 L489), and the inequalities making the outer
Bernstein bound `C_A(b + √(p/(N b)) + p/(N b²)) ≲_A b` (rev4 L478) and `N b² ≲ ε⁻¹` valid.
Lean form: explicit real-power statements for `N ≥ 2`; `Tendsto` for the little-o.

Main declarations: `outerScale`, `force_exponent_inequalities`.
-/

@[expose] public section

namespace CoulombCutoff

open Filter

/-- The splitting radius `b = N^{-1/4}` of rev4 L477. -/
noncomputable def outerScale (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 4 : ℝ))

/-- Exponent facts of §3 (A.S3.7): `p³ M² = N^{23/50}`, `p³M²ε → 0`, `p ≤ N b³`
(so `√(p/(N b)) ≤ b` and `p/(N b²) ≤ b`), and `N b² = N^{1/2} ≤ ε⁻¹`. -/
theorem force_exponent_inequalities :
    (∀ N : ℕ, 1 ≤ N → pScale N ^ 3 * MScale N ^ 2 = (N : ℝ) ^ (23 / 50 : ℝ)) ∧
    Tendsto (fun N : ℕ => pScale N ^ 3 * MScale N ^ 2 * shortCutoff N) atTop (nhds 0) ∧
    (∀ N : ℕ, 1 ≤ N → pScale N ≤ (N : ℝ) * outerScale N ^ 3) ∧
    (∀ N : ℕ, 1 ≤ N → (N : ℝ) * outerScale N ^ 2 ≤ (shortCutoff N)⁻¹) := by
  sorry

end CoulombCutoff
