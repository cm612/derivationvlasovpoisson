module
public import RieszChaos.ProofsB.InfoData.PerturbScoreAlgebra

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- The actual velocity score is jointly continuous whenever the positive
density and its spatial Fréchet derivative are jointly continuous. -/
theorem w1_variant_score_continuous (f : ℝ → Phase → ℝ)
    (hf : ∀ t,Differentiable ℝ (f t)) (hp : ∀ t z,0<f t z)
    (hc : Continuous (fun p : ℝ×Phase=>f p.1 p.2))
    (hD : Continuous (fun p : ℝ×Phase=>fderiv ℝ (f p.1) p.2)) :
    Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2) := by
  let I := ContinuousLinearMap.inr ℝ Pos Pos
  let A (p : ℝ×Phase) : Pos→L[ℝ]ℝ :=
    (f p.1 p.2)⁻¹ • (fderiv ℝ (f p.1) p.2).comp I
  have hac : Continuous A := by
    unfold A
    exact (hc.inv₀ (fun p=>(hp p.1 p.2).ne')).smul
      (hD.clm_comp continuous_const)
  have he (p : ℝ×Phase) : (InnerProductSpace.toDual ℝ Pos).symm (A p)=velocityScore f p.1 p.2 := by
    have H := ((hf p.1) p.2).hasFDerivAt.log (hp p.1 p.2).ne'
    have H' := w1_velocity_score_dual (hp p.1 p.2) H
    apply (InnerProductSpace.toDual ℝ Pos).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change A p=innerSL ℝ (velocityScore f p.1 p.2)
    rw [H']
    unfold A
    ext w
    rfl
  exact ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hac).congr he

end RieszChaos.ProofsB
