module

public import RieszChaos.Proofs.Propagator

@[expose] public section

namespace RieszChaos.ProofsB

open scoped InnerProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The degree-`n+2` coefficient in the product of an adjoint series with its series. -/
noncomputable def varSupOpDegree (B : ℕ → E →L[ℝ] E) (n : ℕ) : E →L[ℝ] E :=
  B (n + 1) + (B (n + 1))† +
    ∑ i ∈ Finset.range (n + 1), (B i)† * B (n - i)

/-- Starting at degree two, the operator coefficients sum to the product with its
constant and linear terms removed. -/
theorem varSupOpDegree_sum (B : ℕ → E →L[ℝ] E) (hs : Summable B)
    (hs' : Summable (fun i => ‖B i‖)) :
    let U := 1 + ∑' i, B i
    HasSum (varSupOpDegree B) (U† * U - 1 - (B 0 + (B 0)†)) := by
  dsimp only
  let adjoint := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)
  have hAdj : HasSum (fun i => (B i)†) ((∑' i, B i)†) :=
    hs.hasSum.map adjoint adjoint.continuous
  have hShift : HasSum (fun i => B (i + 1)) ((∑' i, B i) - B 0) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hs.hasSum
  have hAdjShift : HasSum (fun i => (B (i + 1))†) (((∑' i, B i)†) - (B 0)†) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hAdj
  have hAdjNorm : Summable (fun i => ‖(B i)†‖) := by
    simpa only [LinearIsometryEquiv.norm_map] using hs'
  have hProduct := hasSum_sum_range_mul_of_summable_norm hAdjNorm hs'
  rw [hAdj.tsum_eq] at hProduct
  convert (hShift.add hAdjShift).add hProduct using 1
  · rfl
  rw [LinearIsometryEquiv.map_add, ContinuousLinearMap.adjoint_one]
  simp only [add_mul, mul_add, one_mul, mul_one]
  abel

end RieszChaos.ProofsB
