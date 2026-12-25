module
public import RieszChaos.ProofsB.InfoData.PerturbTopJet
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- The parameter coordinate of the characteristic is fixed. In the
first variation, the possibly large parameter derivative of the previous
field multiplies only the unit projection, while the unknown derivative
of the characteristic multiplies only the spatial derivative. -/
theorem w1_fixed_parameter_first_comp {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : P×X→Y) (ψ : P×X→X) (p : P×X)
    (hF : DifferentiableAt ℝ F (p.1,ψ p)) (hψ : DifferentiableAt ℝ ψ p) :
    ‖fderiv ℝ (fun q=>F (q.1,ψ q)) p‖≤
      ‖fderiv ℝ F (p.1,ψ p)‖+
      ‖(fderiv ℝ F (p.1,ψ p)).comp (ContinuousLinearMap.inr ℝ P X)‖*‖fderiv ℝ ψ p‖ := by
  let T := fderiv ℝ F (p.1,ψ p)
  let D := fderiv ℝ ψ p
  let J := (ContinuousLinearMap.fst ℝ P X).prod D
  have hJ : HasFDerivAt (fun q : P×X=>(q.1,ψ q)) J p :=
    (ContinuousLinearMap.fst ℝ P X).hasFDerivAt.prodMk hψ.hasFDerivAt
  have hd := (hF.hasFDerivAt.comp p hJ).fderiv
  have he : T.comp J=T.comp ((ContinuousLinearMap.inl ℝ P X).comp (ContinuousLinearMap.fst ℝ P X))+
      (T.comp (ContinuousLinearMap.inr ℝ P X)).comp D := by
    apply ContinuousLinearMap.ext
    intro q
    simp [J]
    have h : (q.1,D q)=((q.1,0):P×X)+(0,D q) := by simp
    rw [h,map_add]
  change ‖fderiv ℝ (F ∘ fun q : P×X=>(q.1,ψ q)) p‖≤_
  rw [hd]
  change ‖T.comp J‖≤‖T‖+‖T.comp (ContinuousLinearMap.inr ℝ P X)‖*‖D‖
  rw [he]
  refine (norm_add_le _ _).trans ?_
  apply add_le_add
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
  · exact ContinuousLinearMap.opNorm_comp_le _ _

/-- The partial derivative in the spatial component of the joint
field is exactly the derivative of the fixed-parameter slice. -/
theorem w1_fixed_parameter_partial_deriv {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : P×X→Y) (p : P) (x : X) (hF : DifferentiableAt ℝ F (p,x)) :
    (fderiv ℝ F (p,x)).comp (ContinuousLinearMap.inr ℝ P X)=fderiv ℝ (fun y=>F (p,y)) x := by
  exact (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv.symm

end RieszChaos.ProofsB
