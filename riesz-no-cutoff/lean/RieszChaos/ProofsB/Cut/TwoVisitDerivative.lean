module

public import RieszChaos.ProofsB.Cut.TwoVisitProduct
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
namespace RieszChaos.ProofsB

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

theorem cut_twoVisit_pairs_mono (A : Finset ι) {c S : ι → ℝ}
    (hc : ∀ e ∈ A, 0 ≤ c e) (hle : ∀ e ∈ A, c e ≤ S e) :
    cut_twoVisitPairs A c ≤ cut_twoVisitPairs A S := by
  refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_of_mem_erase hj
  exact mul_le_mul (hle e he) (hle j hj') (hc j hj') ((hc e he).trans (hle e he))

/-- Linearizing a differentiated switch loses one distinct visit in every summand. -/
theorem cut_twoVisit_derivative_sum (A : Finset ι) {c d S : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hc0 : ∀ e ∈ A, 0 ≤ c e) (hc1 : ∀ e ∈ A, c e ≤ 1)
    (hcS : ∀ e ∈ A, c e ≤ S e) (hdS : ∀ e ∈ A, |d e| ≤ B * S e) :
    |(∑ e ∈ A, d e * ∏ e' ∈ A.erase e, (1 - c e')) - ∑ e ∈ A, d e| ≤
      B * cut_twoVisitPairs A S := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold cut_twoVisitPairs
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hb := cut_twoVisit_prod_bounds (A.erase e)
    (fun x hx => hc0 x (Finset.mem_of_mem_erase hx))
    (fun x hx => hc1 x (Finset.mem_of_mem_erase hx))
  have hsum := Finset.sum_le_sum (s := A.erase e) (fun x hx => hcS x (Finset.mem_of_mem_erase hx))
  rw [show d e * (∏ j ∈ A.erase e, (1 - c j)) - d e =
    d e * ((∏ j ∈ A.erase e, (1 - c j)) - 1) by rw [mul_sub, mul_one]]
  simp_rw [← mul_assoc]
  rw [abs_mul, abs_sub_comm, abs_of_nonneg hb.1, ← Finset.mul_sum]
  refine (mul_le_mul (hdS e he) (hb.2.trans hsum) hb.1
    (mul_nonneg hB ((hc0 e he).trans (hcS e he)))).trans_eq ?_
  ring

/-- Rewrite the directional derivative of the switch in the single-factor form. -/
theorem cut_twoVisit_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Finset ι) {c : ι → X → ℝ} {dc : ι → X →L[ℝ] ℝ} {Z : X}
    (hc : ∀ e ∈ A, HasFDerivAt (c e) (dc e) Z) (V : X) :
    fderiv ℝ (fun Z' => 1 - ∏ e ∈ A, (1 - c e Z')) Z V =
      ∑ e ∈ A, dc e V * ∏ e' ∈ A.erase e, (1 - c e' Z) := by
  have hprod := HasFDerivAt.finsetProd (u := A)
    (g := fun e Z' => 1 - c e Z') (g' := fun e => -dc e)
    (fun e he => (hc e he).const_sub 1)
  rw [(hprod.const_sub 1).fderiv]
  simp [← Finset.sum_neg_distrib, mul_comm]

end RieszChaos.ProofsB
