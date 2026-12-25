module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma pairKernelAverage_symm_ordered {N : ℕ} (q : Phase → Phase → ℝ)
    (W : Config N) :
    pairKernelAverage (fun x y : Phase => q x y + q y x) W =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N,
        (if j ≠ k then q (W j) (W k) else 0) := by
  classical
  have hswap := sum_ne_eq_sum_lt_add_swap (N := N) (fun j k => q (W j) (W k))
  unfold pairKernelAverage
  rw [← hswap]

/-- Exact decomposition of the normalised distinct-triple sum into its fully
centred residual and the symmetrised pair projection. -/
lemma tripleDotSum_eq_centred_add_pair
    {N : ℕ} (hN : 2 ≤ N) (μ : Measure Phase)
    (g L : Phase → Phase → Pos) (W : Config N) :
    let m₀ : Phase → Phase → Phase → ℝ := tripleDotKernel g L
    let q : Phase → Phase → ℝ := RieszChaos.ProofsB.inde_q μ m₀
    tripleDotSum g L N W =
      indeA (fun x y z => m₀ x y z - q y z) N W +
        (((N : ℝ) - 2) / (N : ℝ)) *
          pairKernelAverage (fun y z : Phase => q y z + q z y) W := by
  intro m₀ q
  let mc : Phase → Phase → Phase → ℝ := fun x y z => m₀ x y z - q y z
  have hlin : indeA m₀ N W =
      indeA mc N W + indeA (fun _x y z => q y z) N W := by
    unfold indeA mc
    have hpoint : ∀ i j k : Fin N,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0) =
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
              (m₀ (W i) (W j) (W k) - q (W j) (W k)) else 0) +
            (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q (W j) (W k) else 0) := by
      intro i j k
      by_cases h : i ≠ j ∧ j ≠ k ∧ i ≠ k <;> simp [h]
    have hs1 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0) =
        (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            (m₀ (W i) (W j) (W k) - q (W j) (W k)) else 0) +
        (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then q (W j) (W k) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      exact hpoint i j k
    rw [hs1, mul_add]
  have hqpart : indeA (fun _x y z => q y z) N W =
      (((N : ℝ) - 2) / (N : ℝ)) *
        pairKernelAverage (fun y z : Phase => q y z + q z y) W := by
    unfold indeA
    have hsum := RieszChaos.ProofsB.inde_sum_swap (N := N) hN
      (fun j k : Fin N => q (W j) (W k))
    rw [hsum]
    have hpair := pairKernelAverage_symm_ordered q W
    rw [hpair]
    rw [div_eq_mul_inv]
    ring
  calc tripleDotSum g L N W = indeA m₀ N W := rfl
    _ = indeA mc N W + indeA (fun _x y z => q y z) N W := hlin
    _ = indeA mc N W +
          (((N : ℝ) - 2) / (N : ℝ)) *
            pairKernelAverage (fun y z : Phase => q y z + q z y) W := by rw [hqpart]


end RieszChaos.ProofsB.E4Inc
