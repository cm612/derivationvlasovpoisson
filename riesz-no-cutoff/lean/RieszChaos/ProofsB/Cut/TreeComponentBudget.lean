module

public import RieszChaos.ProofsB.Cut.TreeMomentScales
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace RieszChaos.ProofsB

open scoped BigOperators

/-- A component starts with a two-block seed at the square of the unit
rate. Each later block pays one unit rate, regardless of whether its
prediction is kept or bounded by its duration. -/
theorem cut_tree_component_budget {ι : Type*} (A : Finset ι) (l : ι → ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hsize : ∀ i ∈ A, 2 ≤ l i)
    {c : ι → ℝ} (hc : ∀ i ∈ A, 0 ≤ c i ∧ c i ≤ r^2 * r^(l i-2)) :
    ∏ i ∈ A, c i ≤ r ^ (∑ i ∈ A, l i) := by
  classical
  have hle (i : ι) (hi : i ∈ A) : c i ≤ r ^ l i :=
    (hc i hi).2.trans_eq (by rw [← pow_add, Nat.add_sub_of_le (hsize i hi)])
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i hi => (hc i hi).1) hle

/-- For the 32 incident pairs, the total of 64 factors gives exactly the
moment exponent required by E7, even with different component sizes. -/
theorem cut_tree_incident_budget_64 {ι : Type*} (A : Finset ι) (l : ι → ℕ)
    {N : ℕ} (hN : 1 ≤ N) (hsize : ∀ i ∈ A, 2 ≤ l i) (htotal : ∑ i ∈ A, l i = 64)
    {c : ι → ℝ}
    (hc : ∀ i ∈ A, 0 ≤ c i ∧ c i ≤ ((N:ℝ)^(-3/100:ℝ))^2 * ((N:ℝ)^(-3/100:ℝ))^(l i-2)) :
    ∏ i ∈ A, c i ≤ (N:ℝ)^(-192/100:ℝ) := by
  have H := cut_tree_component_budget A l (by positivity) hsize hc
  rw [htotal, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)] at H
  convert H using 1
  norm_num

end RieszChaos.ProofsB
