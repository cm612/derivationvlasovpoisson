module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A smooth reciprocal for the endpoint determinant

The reciprocal agrees with the ordinary reciprocal on a neighbourhood of one,
vanishes near zero, and has bounded derivatives of every fixed order.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RieszChaos.ProofsB

/-- Scalar factor of the regularised inverse in the cofactor formula. -/
noncomputable def sgdReciprocal (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1) * Real.smoothTransition (7 - 4 * t) / t

theorem sgdReciprocal_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) :
    sgdReciprocal t = 0 := by
  simp [sgdReciprocal, Real.smoothTransition.zero_of_nonpos (x := 4 * t - 1) (by linarith)]

theorem sgdReciprocal_eq_zero_of_ge {t : ℝ} (ht : 7 / 4 ≤ t) :
    sgdReciprocal t = 0 := by
  simp [sgdReciprocal, Real.smoothTransition.zero_of_nonpos (x := 7 - 4 * t) (by linarith)]

theorem sgdReciprocal_eq_inv {t : ℝ} (hl : 1 / 2 ≤ t) (hu : t ≤ 3 / 2) :
    sgdReciprocal t = t⁻¹ := by
  rw [sgdReciprocal,
    Real.smoothTransition.one_of_one_le (x := 4 * t - 1) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 7 - 4 * t) (by linarith),
    mul_one, one_div]

theorem sgdReciprocal_contDiff : ContDiff ℝ ∞ sgdReciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with q hq
    exact sgdReciprocal_eq_zero_of_le (mem_Iio.mp hq).le
  · have hleft : ContDiff ℝ ∞ (fun q : ℝ => Real.smoothTransition (4 * q - 1)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have hright : ContDiff ℝ ∞ (fun q : ℝ => Real.smoothTransition (7 - 4 * q)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (hleft.mul hright).contDiffAt.div contDiff_id.contDiffAt ht

theorem sgdReciprocal_hasCompactSupport : HasCompactSupport sgdReciprocal := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ) / 4) (b := 7 / 4)) ?_
  intro t ht
  by_cases hl : t ≤ (1 : ℝ) / 4
  · exact sgdReciprocal_eq_zero_of_le hl
  · exact sgdReciprocal_eq_zero_of_ge (le_of_not_ge
      (fun hu => ht ⟨(lt_of_not_ge hl).le, hu⟩))

theorem sgdReciprocal_iteratedFDeriv_bounded (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ t, ‖iteratedFDeriv ℝ i sgdReciprocal t‖ ≤ C :=
  sgdReciprocal_hasCompactSupport.exists_bound_iteratedFDeriv sgdReciprocal_contDiff m

end RieszChaos.ProofsB

#print axioms RieszChaos.ProofsB.sgdReciprocal_eq_zero_of_le
#print axioms RieszChaos.ProofsB.sgdReciprocal_eq_zero_of_ge
#print axioms RieszChaos.ProofsB.sgdReciprocal_eq_inv
#print axioms RieszChaos.ProofsB.sgdReciprocal_contDiff
#print axioms RieszChaos.ProofsB.sgdReciprocal_hasCompactSupport
#print axioms RieszChaos.ProofsB.sgdReciprocal_iteratedFDeriv_bounded
