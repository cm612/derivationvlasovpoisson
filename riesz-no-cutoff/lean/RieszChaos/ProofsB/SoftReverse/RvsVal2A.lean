module

public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw
public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw1
public import RieszChaos.ProofsB.SoftReverse.RvsGauFour
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace RieszChaos.ProofsB

/-- Scalar bound: `y²/6 ≤ y − log (1 + y)` for `|y| ≤ 1/4`. -/
lemma rvsVal_log_lower {y : ℝ} (hy : |y| ≤ 1 / 4) : y ^ 2 / 6 ≤ y - Real.log (1 + y) := by
  have h1 : |-y| < 1 := by rw [abs_neg]; linarith
  have h2 := Real.abs_log_sub_add_sum_range_le h1 2
  have hs : ∑ i ∈ Finset.range 2, (-y) ^ (i + 1) / ((i : ℝ) + 1) = -y + y ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hs, sub_neg_eq_add, abs_neg] at h2
  have hr : |y| ^ (2 + 1) / (1 - |y|) ≤ y ^ 2 / 3 := by
    rw [div_le_iff₀ (by linarith [abs_nonneg y])]
    have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [hsq]
    nlinarith [mul_nonneg (sq_nonneg |y|) (by linarith [abs_le.mp hy] : (0:ℝ) ≤ 1 / 4 - |y|),
      abs_nonneg y]
  have hle := (abs_le.mp h2).2
  linarith

/-- Operator-norm bound from a pointwise bound. -/
lemma rvsVal_opNorm_le {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (hb : ∀ x : RvsV m, ‖h x‖ ≤ (1 / 4) * ‖x‖) : ‖h‖ ≤ 1 / 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => by linarith [hb x])

/-- **Spectral lower bound.** For a symmetric `h` with `‖h x‖ ≤ ‖x‖/4`, `rvsM h ≥ rvsHS h / 12`. -/
lemma rvsVal_M_lower {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric)
    (hb : ∀ x : RvsV m, ‖h x‖ ≤ (1 / 4) * ‖x‖) : rvsHS h / 12 ≤ rvsM h := by
  obtain ⟨b, lam, hbl, hlam⟩ := rvs_spec h hh
  have hn := rvsVal_opNorm_le h hb
  have hl : ∀ i, -1 < lam i := fun i => by
    linarith [(abs_le.mp ((hlam i).trans hn)).1]
  rw [rvs_M_eig h b lam hbl hl, rvs_HS_eq h b lam hbl]
  have key : ∀ i, lam i ^ 2 / 12 ≤ 1 / 2 * (lam i - Real.log (1 + lam i)) := by
    intro i
    have hli : |lam i| ≤ 1 / 4 := (hlam i).trans hn
    have := rvsVal_log_lower hli
    linarith [this]
  calc (∑ i, lam i ^ 2) / 12 = ∑ i, lam i ^ 2 / 12 := by rw [Finset.sum_div]
    _ ≤ ∑ i, 1 / 2 * (lam i - Real.log (1 + lam i)) := Finset.sum_le_sum fun i _ => key i
    _ = 1 / 2 * ∑ i, (lam i - Real.log (1 + lam i)) := by rw [Finset.mul_sum]

end RieszChaos.ProofsB
