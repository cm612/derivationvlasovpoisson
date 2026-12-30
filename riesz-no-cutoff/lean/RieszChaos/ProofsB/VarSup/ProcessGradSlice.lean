module

public import RieszChaos.ProofsB.IndDT01

@[expose] public section
namespace RieszChaos.ProofsB

theorem varSup_grad_slice {F : Phase × Phase → ℝ} (hd : Differentiable ℝ F)
    (x y : Phase) : DifferentiableAt ℝ (fun v : Pos => F ((position x,v),y)) (velocity x) := by
  set L : Pos →L[ℝ] Phase × Phase :=
    ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)).prod 0 with hL
  have hφ : HasFDerivAt (fun w : Pos => ((position x, w), y)) L (velocity x) := by
    have h1 : HasFDerivAt (fun w : Pos => (position x, w))
        ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) (velocity x) :=
      (hasFDerivAt_const (position x) (velocity x)).prodMk (hasFDerivAt_id (velocity x))
    exact h1.prodMk (hasFDerivAt_const y (velocity x))
  have hGz := (hd (x, y)).hasFDerivAt
  have hcomp := hGz.comp (velocity x) hφ
  exact hcomp.differentiableAt

end RieszChaos.ProofsB
