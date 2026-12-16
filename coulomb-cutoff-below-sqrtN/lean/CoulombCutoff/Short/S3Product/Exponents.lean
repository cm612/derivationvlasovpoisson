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

/-- `x * x^a = x^(1+a)`. -/
lemma mul_rpow_self_aux {x : ℝ} (hx : 0 < x) (a : ℝ) : x * x ^ a = x ^ (1 + a) := by
  rw [Real.rpow_add hx, Real.rpow_one]

/-- Exponent facts of §3 (A.S3.7): `p³ M² = N^{23/50}`, `p³M²ε → 0`, `p ≤ N b³`
(so `√(p/(N b)) ≤ b` and `p/(N b²) ≤ b`), and `N b² = N^{1/2} ≤ ε⁻¹`. -/
theorem force_exponent_inequalities :
    (∀ N : ℕ, 1 ≤ N → pScale N ^ 3 * MScale N ^ 2 = (N : ℝ) ^ (23 / 50 : ℝ)) ∧
    Tendsto (fun N : ℕ => pScale N ^ 3 * MScale N ^ 2 * shortCutoff N) atTop (nhds 0) ∧
    (∀ N : ℕ, 1 ≤ N → pScale N ≤ (N : ℝ) * outerScale N ^ 3) ∧
    (∀ N : ℕ, 1 ≤ N → (N : ℝ) * outerScale N ^ 2 ≤ (shortCutoff N)⁻¹) := by
  have hpos : ∀ N : ℕ, 1 ≤ N → (0 : ℝ) < N := fun N hN => by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN
    have h0 := hpos N hN
    unfold pScale MScale
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((N:ℝ) ^ (1 / 50 : ℝ)), ← Real.rpow_mul h0.le,
      ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    norm_num
  · have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 20 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h0 := hpos N hN
    unfold pScale MScale shortCutoff
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((N:ℝ) ^ (1 / 50 : ℝ)), ← Real.rpow_mul h0.le,
      ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0]
    norm_num
  · intro N hN
    have h0 := hpos N hN
    unfold pScale outerScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_rpow_self_aux h0]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
  · intro N hN
    have h0 := hpos N hN
    unfold shortCutoff outerScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_rpow_self_aux h0, ← Real.rpow_neg h0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

end CoulombCutoff
