module

public import ChaosF.Section7.OuterDefs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Cauchy–Schwarz on the graph of close visits -/

@[expose] public section

namespace ChaosF.Proofs

open Finset Classical

theorem pth_coef_edges {N : ℕ} (S : Finset (Fin N)) (A : Fin N → Fin N → Prop)
    (hs : ∀ i j, A i j ↔ A j i) {D : ℝ}
    (hd : ∀ i ∈ S, (((S.erase i).filter (A i)).card : ℝ) ≤ D)
    (d : Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (A i), (d i + d j)^2) ≤
      4 * D * ∑ i ∈ S, d i ^ 2 := by
  have hrow : (∑ i ∈ S, ∑ _j ∈ (S.erase i).filter (A i), d i ^ 2) ≤
      D * ∑ i ∈ S, d i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg _)
  have hcol : (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (A i), d j ^ 2) =
      ∑ i ∈ S, ∑ _j ∈ (S.erase i).filter (A i), d i ^ 2 := by
    simp_rw [← filter_ne',sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [hs i j, ne_comm]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (A i), (2 * d i ^ 2 + 2 * d j ^ 2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (d i - d j)]
    _ ≤ _ := by
      simp_rw [sum_add_distrib, ← mul_sum]
      rw [hcol]
      linarith

theorem pth_coef_sum {N : ℕ} (S : Finset (Fin N)) (A : Fin N → Fin N → Prop)
    (hs : ∀ i j, A i j ↔ A j i) {D B V : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i ∈ S, (((S.erase i).filter (A i)).card : ℝ) ≤ D)
    (d : Fin N → ℝ) (f : Fin N → Fin N → ℝ)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S.erase i, f i j ≠ 0 → A i j)
    (hb : ∑ i ∈ S, d i ^ 2 ≤ B)
    (hv : ∑ i ∈ S, ∑ j ∈ S.erase i, f i j ^ 2 ≤ V) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j * (d i + d j)) ^ 2 ≤ V * (4 * D * B) := by
  let E := fun i => (S.erase i).filter (A i)
  have hEq : (∑ i ∈ S, ∑ j ∈ S.erase i, f i j * (d i + d j)) =
      ∑ i ∈ S, ∑ j ∈ E i, f i j * (d i + d j) := by
    refine sum_congr rfl fun i hi => (sum_subset (filter_subset _ _) fun j hj hj' => ?_).symm
    have h0 : f i j = 0 := by
      by_contra h
      exact hj' (mem_filter.mpr ⟨hj,hsupp i hi j hj h⟩)
    rw [h0,zero_mul]
  have hV : ∑ i ∈ S, ∑ j ∈ E i, f i j ^ 2 ≤ V :=
    le_trans (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun j _ _ => sq_nonneg (f i j)) hv
  have hB : ∑ i ∈ S, ∑ j ∈ E i, (d i + d j)^2 ≤ 4 * D * B :=
    (pth_coef_edges S A hs hd d).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have hcs := sum_mul_sq_le_sq_mul_sq (S.sigma E)
    (fun p => f p.1 p.2) (fun p => d p.1 + d p.2)
  simp only [sum_sigma] at hcs
  rw [hEq]
  exact hcs.trans (mul_le_mul hV hB (by positivity) ((by positivity : 0 ≤ ∑ i ∈ S,
    ∑ j ∈ E i, f i j ^ 2).trans hV))

end ChaosF.Proofs
