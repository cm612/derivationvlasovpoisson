module

public import RieszChaos.ProofsB.Cut.AsmDiagonal

@[expose] public section
namespace RieszChaos.ProofsB

set_option maxHeartbeats 500000 in
/-- Compare the diagonal derivative of a jointly differentiable multiplier
to the difference of its two partial derivatives. -/
theorem cut_asm_partial_difference
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X × ℝ → ℝ} {x U : X} {u a : ℝ} {γ : ℝ → X} (hγ : HasDerivAt γ U 0)
    (hγ0 : γ 0 = x)
    (hF : DifferentiableAt ℝ F (x,u))
    (hdiag : HasDerivAt (fun t => F (γ t, u-t)) a 0) :
    fderiv ℝ (fun y => F (y,u)) x U - deriv (fun w => F (x,w)) u = a := by
  let L := fderiv ℝ F (x,u)
  have hX : HasFDerivAt (fun y : X => (y,u))
    ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
  have hU : HasDerivAt (fun w : ℝ => (x,w)) ((0 : X),(1 : ℝ)) u :=
    (hasDerivAt_const u x).prodMk (hasDerivAt_id u)
  have hUD : HasDerivAt (fun t : ℝ => u-t) (-1) 0 :=
    by simpa only [id_eq] using (hasDerivAt_id (0:ℝ)).const_sub u
  have hpair : HasDerivAt (fun t => (γ t, u-t)) (U,-1) 0 := hγ.prodMk hUD
  have hι := HasFDerivAt.comp x hF.hasFDerivAt hX
  have hο := HasFDerivAt.comp_hasDerivAt u hF.hasFDerivAt hU
  have hdiag' := HasFDerivAt.comp_hasDerivAt_of_eq 0 hF.hasFDerivAt hpair
    (show (x,u) = (γ 0,u - 0) by simp [hγ0])
  have hd : L (U,-1) = a := hdiag'.unique hdiag
  change fderiv ℝ (F ∘ fun y : X => (y,u)) x U -
    deriv (F ∘ fun w : ℝ => (x,w)) u = _
  rw [hι.fderiv, hο.deriv, ← hd]
  change L (U,0) - L (0,1) = L (U,-1)
  rw [← map_sub]
  congr 1
  simp

end RieszChaos.ProofsB
