module

public import RieszChaos.ProofsB.SoftReverse.RvsDefs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators

namespace RieszChaos.ProofsB

variable {m N : ℕ}

/-- The unnormalised double sum `Σ_{i∈S} Σ_{j∈S, j≠i} ⟪x i, h (x j)⟫`. -/
noncomputable def rvsGsum (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N))
    (x : Fin N → RvsV m) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, inner ℝ (x i) (h (x j))

/-- Linear coefficient of `x k` in `rvsForm`: `b = (#S)⁻¹ Σ_{j∈S, j≠k} h (x j)` (0 if `k ∉ S`). -/
noncomputable def rvsB (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N)) (k : Fin N)
    (x : Fin N → RvsV m) : RvsV m :=
  if k ∈ S then ((S.card : ℝ)⁻¹) • ∑ j ∈ S.erase k, h (x j) else 0

lemma rvsForm_eq_gsum (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N)) (x : Fin N → RvsV m) :
    rvsForm h S x = (1 / 2 : ℝ) * ((S.card : ℝ)⁻¹ * rvsGsum h S x) := rfl

/-- Splitting off the index `k` in `rvsGsum` when the `k`-th variable is replaced by `v`. -/
lemma rvsGsum_update (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N)) (x : Fin N → RvsV m)
    {k : Fin N} (hk : k ∈ S) (v : RvsV m) :
    rvsGsum h S (Function.update x k v)
      = ∑ j ∈ S.erase k, inner ℝ v (h (x j))
        + ∑ i ∈ S.erase k, (inner ℝ (x i) (h v)
          + ∑ j ∈ (S.erase i).erase k, inner ℝ (x i) (h (x j))) := by
  unfold rvsGsum
  rw [← Finset.add_sum_erase S _ hk]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rw [Function.update_self, Function.update_of_ne hjk]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    have hkmem : k ∈ S.erase i := Finset.mem_erase.2 ⟨fun e => hik e.symm, hk⟩
    rw [← Finset.add_sum_erase (S.erase i) _ hkmem, Function.update_of_ne hik,
      Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hjk]

lemma rvsB_update (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N)) (k : Fin N)
    (x : Fin N → RvsV m) (y : RvsV m) :
    rvsB h S k (Function.update x k y) = rvsB h S k x := by
  unfold rvsB
  split_ifs with hk
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rfl

/-- The affine identity in the `k`-th variable: `rvsForm (update x k y) = rvsForm (update x k 0)
+ ⟪rvsB h S k x, y⟫` for symmetric `h`. -/
lemma rvsForm_update_affine (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric)
    (S : Finset (Fin N)) (k : Fin N) (x : Fin N → RvsV m) (y : RvsV m) :
    rvsForm h S (Function.update x k y)
      = rvsForm h S (Function.update x k 0) + inner ℝ (rvsB h S k x) y := by
  by_cases hk : k ∈ S
  · have hsplit := rvsGsum_update h S x hk y
    have hsplit0 := rvsGsum_update h S x hk 0
    have hB : rvsB h S k x = ((S.card : ℝ)⁻¹) • ∑ j ∈ S.erase k, h (x j) := if_pos hk
    have e1 : ∑ j ∈ S.erase k, inner ℝ y (h (x j))
        = inner ℝ (∑ j ∈ S.erase k, h (x j)) y := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun j _ => real_inner_comm (h (x j)) y
    have e2 : ∑ i ∈ S.erase k, inner ℝ (x i) (h y)
        = inner ℝ (∑ j ∈ S.erase k, h (x j)) y := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => (hs (x i) y).symm
    rw [rvsForm_eq_gsum, rvsForm_eq_gsum, hsplit, hsplit0, hB, real_inner_smul_left]
    simp only [inner_zero_left, inner_zero_right, map_zero, Finset.sum_const_zero, zero_add,
      add_zero, Finset.sum_add_distrib]
    rw [e1, e2]
    ring
  · have hB : rvsB h S k x = 0 := if_neg hk
    rw [hB, inner_zero_left, add_zero, rvsForm_eq_gsum, rvsForm_eq_gsum]
    congr 2
    unfold rvsGsum
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := fun e => hk (e ▸ hi)
    rw [Function.update_of_ne hik, Function.update_of_ne hik]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := fun e => hk (e ▸ Finset.mem_of_mem_erase hj)
    rw [Function.update_of_ne hjk, Function.update_of_ne hjk]

end RieszChaos.ProofsB
