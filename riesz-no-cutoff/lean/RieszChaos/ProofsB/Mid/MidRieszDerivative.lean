module
public import RieszChaos.ProofsB.Mid.MidRieszVector
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 256
set_option maxSynthPendingDepth 8
/-- Postcomposition by the real Riesz isometry lifts to an exact
isometry of velocity linear operators. -/
noncomputable def midRieszDerivativeCLM : (Pos→L[ℝ] (Pos→L[ℝ] ℝ))→L[ℝ](Pos→L[ℝ] Pos) :=
  ContinuousLinearMap.compL ℝ Pos (Pos→L[ℝ] ℝ) Pos midRieszCLM

theorem mid_riesz_derivative_norm (D : Pos→L[ℝ](Pos→L[ℝ] ℝ)) : ‖midRieszDerivativeCLM D‖=‖D‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound (midRieszDerivativeCLM D) (norm_nonneg D)
    intro v
    change ‖midRieszCLM (D v)‖≤‖D‖*‖v‖
    rw [mid_riesz_norm]
    exact D.le_opNorm v
  · apply D.opNorm_le_bound (norm_nonneg (midRieszDerivativeCLM D))
    intro v
    rw [←mid_riesz_norm (D v)]
    exact (midRieszDerivativeCLM D).le_opNorm v

/-- Exact derivative identity, with no dimension or norm loss. -/
theorem mid_riesz_fderiv (g : Pos→(Pos→L[ℝ] ℝ)) (v : Pos) (hg : DifferentiableAt ℝ g v) :
    fderiv ℝ (fun w=>midRieszCLM (g w)) v=midRieszDerivativeCLM (fderiv ℝ g v) :=
  (midRieszCLM.hasFDerivAt.comp v hg.hasFDerivAt).fderiv

/-- Second derivative norm also preserved by the same construction. -/
theorem mid_riesz_second_fderiv_norm (g : Pos→(Pos→L[ℝ] ℝ)) (hg : ContDiff ℝ 2 g) (v : Pos) :
    ‖fderiv ℝ (fderiv ℝ (fun w=>midRieszCLM (g w))) v‖=‖fderiv ℝ (fderiv ℝ g) v‖ := by
  have h1 : ∀ w,fderiv ℝ (fun u=>midRieszCLM (g u)) w=midRieszDerivativeCLM (fderiv ℝ g w) :=
    fun w=>mid_riesz_fderiv g w (hg.differentiable (by norm_num) w)
  have he : fderiv ℝ (fun u=>midRieszCLM (g u))=fun w=>midRieszDerivativeCLM (fderiv ℝ g w) := funext h1
  rw [he]
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) v := (hg.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero v
  change ‖fderiv ℝ (midRieszDerivativeCLM ∘ fderiv ℝ g) v‖=‖fderiv ℝ (fderiv ℝ g) v‖
  rw [(midRieszDerivativeCLM.hasFDerivAt.comp v hgd.hasFDerivAt).fderiv]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound (midRieszDerivativeCLM.comp (fderiv ℝ (fderiv ℝ g) v)) (norm_nonneg (fderiv ℝ (fderiv ℝ g) v))
    intro w
    change ‖midRieszDerivativeCLM (fderiv ℝ (fderiv ℝ g) v w)‖≤_
    rw [mid_riesz_derivative_norm]
    exact (fderiv ℝ (fderiv ℝ g) v).le_opNorm w
  · apply ContinuousLinearMap.opNorm_le_bound (fderiv ℝ (fderiv ℝ g) v) (norm_nonneg (midRieszDerivativeCLM.comp (fderiv ℝ (fderiv ℝ g) v)))
    intro w
    rw [←mid_riesz_derivative_norm (fderiv ℝ (fderiv ℝ g) v w)]
    exact ((midRieszDerivativeCLM).comp (fderiv ℝ (fderiv ℝ g) v)).le_opNorm w
end RieszChaos.ProofsB
