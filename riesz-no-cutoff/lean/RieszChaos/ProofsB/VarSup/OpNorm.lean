module

public import RieszChaos.ProofsB.VarSup.OperatorSeries

@[expose] public section

namespace RieszChaos.ProofsB

open scoped InnerProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Absolute convergence of the operator coefficients starting at degree two. -/
theorem varSupOpDegree_norm (B : ℕ → E →L[ℝ] E) (hs : Summable (fun i => ‖B i‖)) :
    Summable (fun n => ‖varSupOpDegree B n‖) := by
  have hShift : Summable (fun n => ‖B (n + 1)‖) := (summable_nat_add_iff 1).mpr hs
  have hNormNorm : Summable (fun n => ‖‖B n‖‖) := by
    simpa only [norm_norm] using hs
  have hProduct := (hasSum_sum_range_mul_of_summable_norm hNormNorm hNormNorm).summable
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    ((hShift.add hShift).add hProduct)
  intro n
  unfold varSupOpDegree
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [LinearIsometryEquiv.norm_map] using norm_add_le (B (n + 1)) ((B (n + 1))†)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa only [LinearIsometryEquiv.norm_map] using norm_mul_le ((B i)†) (B (n - i))

end RieszChaos.ProofsB
