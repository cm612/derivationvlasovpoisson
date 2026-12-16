module

public import CoulombCutoff.Conventions
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Numerology of §2

Realises the exponent identities and inequalities of rev4 §2 (node A.S2.17, Q15):
`N ε² ≤ 1` for `ε = N^{-51/100}`, `ε^{-2} = N^{51/50}` (acceleration bound), `√(p/N) = N^{-43/100}`
(the TV exponent), and that `e^{-βp}` beats every power of `N` (so that the exceptional events of
size `e^{-Bp}` are `O_D(N^{-D})`).  The tight margins of §4 are in `S4Average/Exponents.lean`.
-/

@[expose] public section

namespace CoulombCutoff

open Filter Topology

/-- `N ε² ≤ 1` (rev4 §2.1; A.S2.17). -/
theorem N_mul_shortCutoff_sq_le (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) * shortCutoff N ^ 2 ≤ 1 := by
  sorry

/-- `ε^{-2} = N^{51/50}` (A.S2.17). -/
theorem shortCutoff_inv_sq (N : ℕ) (hN : 1 ≤ N) : (shortCutoff N ^ 2)⁻¹ = (N : ℝ) ^ (51 / 50 : ℝ) := by
  unfold shortCutoff; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]; norm_num

/-- `√(p / N) = N^{-43/100}`, `p = N^{7/50}` (A.S2.17). -/
theorem sqrt_pScale_div (N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (pScale N / N) = (N : ℝ) ^ (-(43 / 100 : ℝ)) := by
  unfold pScale; rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity), ← Real.rpow_mul (by positivity)]; norm_num

/-- `N^a e^{-β p} → 0` for `β > 0` and every real `a` (A.S2.17). -/
theorem tendsto_rpow_mul_exp_neg_pScale (β a : ℝ) (hβ : 0 < β) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ a * Real.exp (-(β * pScale N))) atTop (𝓝 0) := by
  sorry

end CoulombCutoff
