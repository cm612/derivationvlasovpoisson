module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public section

namespace RieszChaos.ProofsB

/-- A forest with the non-root labels listed after their parents. A missing
parent index indicates an edge whose parent position is fixed in the fiber. -/
structure SgfForestOrder (k : ℕ) where
  parent : Fin k → Option (Fin k)
  parent_lt : ∀ i j, parent i = some j → j.val < i.val

/-- The linear part of the free relative-position chart, with one coordinate
per edge. Fixed root positions and free displacements only add translations. -/
noncomputable def sgfIncidence {k : ℕ} (B : SgfForestOrder k)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (Fin k → X) →L[ℝ] (Fin k → X) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj i - (B.parent i).elim 0 ContinuousLinearMap.proj

/-- The inverse norm is bounded by the number of possible ancestors plus one.
This bound is uniform in the forest and also applies to the empty chart. -/
theorem sgf_incidence_norm_lower {k : ℕ} (B : SgfForestOrder k)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Fin k → X) :
    ‖x‖ ≤ (k + 1 : ℝ) * ‖sgfIncidence B X x‖ := by
  let y := sgfIncidence B X x
  have hcoord (t : ℕ) : ∀ i : Fin k, i.val = t → ‖x i‖ ≤ (t + 1 : ℝ) * ‖y‖ := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro i hi
      have hz : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
      cases hp : B.parent i with
      | none =>
        have heq : y i = x i := by simp [y, sgfIncidence, hp]
        rw [← heq]
        calc
          ‖y i‖ ≤ ‖y‖ := hz
          _ ≤ (t + 1 : ℝ) * ‖y‖ := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (t : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) t]) (norm_nonneg y)
      | some j =>
        have hj : j.val < t := hi ▸ B.parent_lt i j hp
        have heq : y i = x i - x j := by simp [y, sgfIncidence, hp]
        have heq' : x i = y i + x j := by rw [heq, sub_add_cancel]
        have hj' : (j.val : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
        have hprev := (ih j.val hj j rfl).trans (mul_le_mul_of_nonneg_right hj' (norm_nonneg y))
        rw [heq']
        calc
          ‖y i + x j‖ ≤ ‖y i‖ + ‖x j‖ := norm_add_le _ _
          _ ≤ ‖y‖ + (t : ℝ) * ‖y‖ := add_le_add hz hprev
          _ = (t + 1 : ℝ) * ‖y‖ := by ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hi : (i.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right i.isLt.le 1
  exact (hcoord i.val i rfl).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg y))

#print axioms sgf_incidence_norm_lower

/-- The reduced incidence map has nonzero determinant for every parent order. -/
theorem sgf_incidence_det_ne_zero {k : ℕ} (B : SgfForestOrder k)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    (sgfIncidence B X).det ≠ 0 := by
  have hinj : Function.Injective (sgfIncidence B X) := by
    intro x y h
    have hsub : sgfIncidence B X (x - y) = 0 := by rw [map_sub, h, sub_self]
    have hnorm := sgf_incidence_norm_lower B (x - y)
    rw [hsub, norm_zero, mul_zero] at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  intro h
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hinj)

#print axioms sgf_incidence_det_ne_zero

end RieszChaos.ProofsB
