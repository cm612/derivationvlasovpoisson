module

public import RieszChaos.Proofs.GoodPoints
public import RieszChaos.Proofs.PosteriorJointDerivatives

/-! # Fisher entry integrability follows from the existing derivative bounds -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

/-- The bounded, jointly measurable parameter scores have
integrable products against each actual density. This works also
on the faces of the closed doubled box. -/
theorem infoGram_active_fisher_integrable {ell m : ℕ} {a C : ℝ} (ha : 0 < a)
    (g : ParameterSpace ell→Phase→ℝ)
    (hm : JointMeasurableOnDoubledBox g a)
    (hD : paramLogDerivativeBound g a m C)
    (hgp : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (g η)) :
    fisherEntryIntegrable g a := by
  let V := doubledParameterBox a ell
  have hlog : Measurable (fun p : V×Phase=>Real.log (g p.1 p.2)) := Measurable.log hm
  have hd := hD.1
  have hscore (i : Fin ell) : Measurable (fun p : V×Phase=>fisherScore g a p.1 p.2 i) := by
    change Measurable (fun p : doubledParameterBox a ell×Phase=>
      fderivWithin ℝ (fun x=>Real.log (g x p.2)) (doubledParameterBox a ell) p.1 (EuclideanSpace.single i (1:ℝ)))
    change Measurable (fun p : doubledParameterBox a ell×Phase=>Real.log (g p.1 p.2)) at hlog
    rw [doubled_box_eq_cube a] at hlog hd ⊢
    exact joint_score_measurable (2*a) (by positivity) (fun η z=>Real.log (g η z)) hlog hd i
  intro η hη i j
  let η' : V := ⟨η,hη⟩
  have hMap : Measurable (fun z : Phase=>(η',z)) := measurable_const.prodMk measurable_id
  have hg : Measurable (g η) := hm.comp hMap
  have hi : Measurable (fun z=>fisherScore g a η z i) := (hscore i).comp hMap
  have hj : Measurable (fun z=>fisherScore g a η z j) := (hscore j).comp hMap
  let B := C*(m:ℝ)^9
  have hb (i : Fin ell) (z : Phase) : |fisherScore g a η z i| ≤ B :=
    score_bound_on_box g a C m ha hD η hη i z
  refine ((hgp η hη).integrable.const_mul (B^2)).mono'
    ((hi.mul hj).mul hg).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z=>by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg ((hgp η hη).positive z).le,pow_two]
    have hh := mul_le_mul (hb i z) (hb j z) (abs_nonneg _)
      ((abs_nonneg _).trans (hb i z))
    exact mul_le_mul_of_nonneg_right hh ((hgp η hη).positive z).le

end RieszChaos.ProofsB
