module
public import RieszChaos.ProofsB.Mid.MidRieszDerivative
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 256
set_option maxSynthPendingDepth 8

/-- Exact second velocity derivative through the vector Riesz map,
including the operator into first derivatives. -/
theorem mid_riesz_second_fderiv (g : Pos→(Pos→L[ℝ] ℝ)) (hg : ContDiff ℝ 2 g) (v : Pos) :
    fderiv ℝ (fderiv ℝ (fun w=>midRieszCLM (g w))) v =
      midRieszDerivativeCLM.comp (fderiv ℝ (fderiv ℝ g) v) := by
  have he : fderiv ℝ (fun u=>midRieszCLM (g u))=midRieszDerivativeCLM ∘ fderiv ℝ g :=
    funext (fun w=>mid_riesz_fderiv g w (hg.differentiable (by norm_num) w))
  rw [he]
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) v := (hg.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero v
  exact (midRieszDerivativeCLM.hasFDerivAt.comp v hgd.hasFDerivAt).fderiv
end RieszChaos.ProofsB
