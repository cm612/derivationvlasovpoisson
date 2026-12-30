module

public import RieszChaos.ProofsB.SoftReverse.RvsFinR
public import RieszChaos.ProofsB.SoftReverse.RvsSamDefs
public import RieszChaos.Setting.Empirical
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Off-diagonal sum over `i < j` of a symmetric array is half the sum over `i ≠ j`. -/
lemma rvsTra_sum_lt {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, (if i < j then f i j else 0)
      = (1 / 2 : ℝ) * ∑ i, ∑ j, (if i ≠ j then f i j else 0) := by
  have hsplit : ∀ i j, (if i ≠ j then f i j else 0)
      = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hswap : ∑ i, ∑ j, (if j < i then f i j else 0)
      = ∑ i, ∑ j, (if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [hswap]
  ring

/-- The sum over `j ∈ univ.erase i` as a sum over all `j` with `i ≠ j`. -/
lemma rvsTra_sum_erase {N : ℕ} (g : Fin N → ℝ) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, g j = ∑ j, (if i ≠ j then g j else 0) := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [ne_comm]

/-- `rvsForm` over all coordinates as a sum over `i ≠ j`. -/
lemma rvsTra_form_eq {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) (x : Fin N → RvsV m) :
    rvsForm h Finset.univ x
      = (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i, ∑ j, (if i ≠ j then inner ℝ (x i) (h (x j)) else 0)) := by
  unfold rvsForm
  rw [Finset.card_univ, Fintype.card_fin]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact rvsTra_sum_erase (fun j => inner ℝ (x i) (h (x j))) i

/-- The pair statistic minus the quadratic form, as a sum over `i ≠ j`. -/
lemma rvsTra_form_identity {m N : ℕ} (H : Phase → Phase → ℝ) (hHs : ∀ z w, H z w = H w z)
    (e : Phase → RvsV m) (h : RvsV m →L[ℝ] RvsV m) (hh : RvsSymm h) (Z : Config N) :
    pairKernelAverage H Z - rvsForm h Finset.univ (fun i => e (Z i))
      = (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i, ∑ j,
          (if i ≠ j then H (Z i) (Z j) - inner ℝ (e (Z i)) (h (e (Z j))) else 0)) := by
  have h1 : ∑ i, ∑ j, (if i < j then H (Z i) (Z j) else 0)
      = (1 / 2 : ℝ) * ∑ i, ∑ j, (if i ≠ j then H (Z i) (Z j) else 0) :=
    rvsTra_sum_lt (fun i j => H (Z i) (Z j)) (fun i j => hHs _ _)
  have hsym : ∀ i j : Fin N, inner ℝ (e (Z i)) (h (e (Z j)))
      = inner ℝ (e (Z j)) (h (e (Z i))) := by
    intro i j
    rw [hh, real_inner_comm]
  have h3 : ∑ i, ∑ j, (if i ≠ j then H (Z i) (Z j) - inner ℝ (e (Z i)) (h (e (Z j))) else 0)
      = (∑ i, ∑ j, (if i ≠ j then H (Z i) (Z j) else 0))
        - ∑ i, ∑ j, (if i ≠ j then inner ℝ (e (Z i)) (h (e (Z j))) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  unfold pairKernelAverage
  rw [rvsTra_form_eq, h3, h1]
  ring

end RieszChaos.ProofsB
