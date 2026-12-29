module

public import RieszChaos.ProofsB.SigmaReduction

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

/-- Identity of the centred covariance implies identity on the full space,
since both propagators in the covariance fix the constant functions. -/
theorem varSup_sigma_eq_one_of_centredSigma_eq_one
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T)
    (hcentred : centredSigmaOperator D t ht = 1) :
    Sigma_t D.Ufam t = 1 := by
  let _ := D.finiteMeasure
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  let μ := vlasovMeasure f 0
  have hconstant : Sigma_t D.Ufam t (constOneLp μ) = constOneLp μ := by
    unfold Sigma_t U_t
    rw [ContinuousLinearMap.comp_apply, constOneLp,
      D.adjoint_fixesConstants t ht 1, D.fixesConstants t ht 1]
  apply ContinuousLinearMap.ext
  intro x
  let y : centredL2 μ :=
    ⟨x - integralCLM₂ μ x • constOneLp μ, sub_smul_constOneLp_mem_centredL2 x⟩
  have hy : Sigma_t D.Ufam t (y : Lp ℝ 2 μ) = (y : Lp ℝ 2 μ) := by
    have h := congrArg (fun A : centredL2 μ →L[ℝ] centredL2 μ =>
      (A y : Lp ℝ 2 μ)) hcentred
    exact h
  change Sigma_t D.Ufam t x = x
  have hx : (y : Lp ℝ 2 μ) + integralCLM₂ μ x • constOneLp μ = x :=
    sub_add_cancel _ _
  calc
    Sigma_t D.Ufam t x = Sigma_t D.Ufam t (y + integralCLM₂ μ x • constOneLp μ) :=
      congrArg (Sigma_t D.Ufam t) hx.symm
    _ = (y : Lp ℝ 2 μ) + integralCLM₂ μ x • constOneLp μ := by
      rw [map_add, map_smul, hy, hconstant]
    _ = x := hx

end RieszChaos.ProofsB
