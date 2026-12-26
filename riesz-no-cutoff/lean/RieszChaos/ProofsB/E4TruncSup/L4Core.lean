module

public import RieszChaos.ProofsB.M2DyadicMeshAssembly
public import RieszChaos.ProofsB.M2L2Minkowski
public import RieszChaos.ProofsB.EcQSup
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.M2L4

lemma fourthRoot_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x ^ (1 / 4 : ℝ) :=
  Real.rpow_nonneg hx _

lemma fourthRoot_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
  rw [← Real.rpow_natCast]
  have h : ((1 / 4 : ℝ) * (4 : ℕ)) = (1 : ℝ) := by norm_num
  rw [← Real.rpow_mul hx, h, Real.rpow_one]

lemma fourthRoot_le_of_pow_four_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ (4 : ℕ) ≤ y) : x ≤ y ^ (1 / 4 : ℝ) := by
  have h1 : (x ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ y ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx] at h1
  have hc : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
  rwa [hc, Real.rpow_one] at h1

lemma fourthRoot_sq_eq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  rcases hx.lt_or_eq with hpos | hzero
  · rw [sq, ← Real.rpow_add hpos]
    congr 1; norm_num
  · rw [← hzero]
    simp

lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (Real.sqrt x) ^ n = Real.sqrt (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx n), pow_succ]

lemma geom_partial_sum_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, x ^ (k + 1) ≤ x / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have hpow : ∀ K : ℕ, ∑ k ∈ Finset.range K, x ^ (k + 1) = x * (1 - x ^ K) / (1 - x) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [hpow K]
  have hxK : 0 ≤ x ^ K := pow_nonneg hx0 K
  have hle : x * (1 - x ^ K) ≤ x * 1 := by
    apply mul_le_mul_of_nonneg_left _ hx0
    linarith
  calc x * (1 - x ^ K) / (1 - x) ≤ x * 1 / (1 - x) := by
        exact div_le_div_of_nonneg_right hle h1.le
    _ = x / (1 - x) := by ring

end RieszChaos.ProofsB.M2L4
