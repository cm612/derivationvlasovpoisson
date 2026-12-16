module

public import CoulombCutoff.Conventions
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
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
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold shortCutoff
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_one_add' hN0.le (by norm_num)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)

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
  have h1 : Tendsto (fun N : ℕ => pScale N) atTop atTop := by
    unfold pScale
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => x ^ (a / (7 / 50 : ℝ)) * Real.exp (-(β * x))) atTop (𝓝 0) := by
    simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / (7 / 50 : ℝ)) β hβ
  refine (h2.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp, pScale]
  rw [← Real.rpow_mul hN0.le]
  congr 2
  field_simp

end CoulombCutoff
