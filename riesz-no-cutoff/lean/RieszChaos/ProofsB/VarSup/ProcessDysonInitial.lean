module

public import RieszChaos.ProofsB.AdjointRep
public import RieszChaos.Proofs.BeOpenPos

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- At the initial time the Dyson solution agrees pointwise with the continuous
adjoint representative. -/
theorem varSup_dyson_initial (hf : BaseProfile α T f) (h1 : 1 < α)
    (hm : α ≤ maxSubcriticalAlpha) (D : LinearisedData α T f) (φ : ProcessTest f T)
    (ψ : AdjointRepresentative D φ) {t : ℝ} (ht : t ∈ processTimeInterval T) (x : Phase) :
    dysonSol α f D.Φ φ t 0 x = ψ.ψ t x := by
  have h0 : (0 : ℝ) ∈ processTimeInterval T := ⟨le_rfl, hf.hT.le⟩
  have h0p := mem_profileTimeInterval_of_mem_processTimeInterval h0
  have : (vlasovMeasure f 0).IsOpenPosMeasure :=
    Proofs.be_openPos_of_pos ((hf.schwartz.contDiff 0 h0p).continuous.measurable) (hf.positive 0 h0p)
  have hdy : Continuous (fun z => dysonSol α f D.Φ φ t 0 z) :=
    (dysonSol_continuous hf h1 hm D.frame φ).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun z => ⟨ht, h0, mem_univ z⟩)
  have hψ : Continuous (ψ.ψ t) :=
    ψ.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨ht, mem_univ z⟩)
  have hclass : dysonSolClass hf h1 hm D φ ht 0 = adjointTestClass D φ t :=
    dysonSolClass_eq_Ufam_adjoint hf h1 hm D φ ht 0 h0 ht.1
  have heq : (fun z => dysonSol α f D.Φ φ t 0 z) =ᵐ[vlasovMeasure f 0] ψ.ψ t := by
    have hcoef := dysonSolClass_coeFn hf h1 hm D φ ht h0
    rw [hclass] at hcoef
    exact hcoef.symm.trans (ψ.ae_eq t ht).symm
  exact congrFun ((Continuous.ae_eq_iff_eq (μ := vlasovMeasure f 0) hdy hψ).mp heq) x

/-- The backward Dyson solution takes the prescribed value at the terminal time. -/
theorem varSup_dyson_terminal (hf : BaseProfile α T f) (h1 : 1 < α)
    (hm : α ≤ maxSubcriticalAlpha) (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t : ℝ} (ht : t ∈ processTimeInterval T) (x : Phase) :
    dysonSol α f D.Φ φ t t x = φ.toFun t x := by
  rw [dysonSol_integral_eq hf h1 hm D.frame φ ht ht le_rfl x, intervalIntegral.integral_same, sub_zero]

end RieszChaos.ProofsB
