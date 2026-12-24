module
public import ChaosF.Section5.Proofs.SpatialJetMeasurable
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter
open scoped Topology

section
variable {A X Y : Type*} [MeasurableSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Differentiation under a finite measure integral using only spatial
smoothness, parameter measurability, and uniform derivative domination.
This avoids imposing artificial time differentiability. -/
theorem integral_spatial_step (μ : Measure A) [IsFiniteMeasure μ]
    (F : A → X → Y) (hm : ∀ x,Measurable (fun a=>F a x))
    (hC : ∀ a,ContDiff ℝ 1 (F a))
    (M : ℝ) (hM : ∀ a x,‖F a x‖≤M ∧ ‖fderiv ℝ (F a) x‖≤M) :
    let G := fun x=>∫ a,F a x ∂μ
    ContDiff ℝ 1 G ∧ (∀ x, fderiv ℝ G x = ∫ a,fderiv ℝ (F a) x ∂μ) := by
  let D := fun a=>fderiv ℝ (F a)
  have hmeD (x : X) : Measurable (fun a=>D a x) :=
    measurable_spatial_fderiv F hm (fun a=>(hC a).differentiable (by norm_num)) x
  have hI (x : X) : Integrable (fun a=>F a x) μ :=
    (integrable_const M).mono' (hm x).aestronglyMeasurable (Eventually.of_forall fun a=>(hM a x).1)
  have he (x : X) : HasFDerivAt (fun y=>∫ a,F a y ∂μ) (∫ a,D a x ∂μ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=fun y a=>F a y) (F':=fun y a=>D a y) (bound:=fun _=>M) (s:=univ)
      (by simp) (Eventually.of_forall fun y=>(hm y).aestronglyMeasurable) (hI x)
      (hmeD x).aestronglyMeasurable ?_ (integrable_const M) ?_
    · exact Eventually.of_forall fun a y _=>(hM a y).2
    · exact Eventually.of_forall fun a y _=>((hC a).differentiable (by norm_num) y).hasFDerivAt
  have hDeq : fderiv ℝ (fun y=>∫ a,F a y ∂μ) = fun x=>∫ a,D a x ∂μ :=
    funext fun x=>(he x).fderiv
  have hcont : Continuous (fun x=>∫ a,D a x ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply continuousAt_of_dominated (bound:=fun _=>M)
    · exact Eventually.of_forall fun y=>(hmeD y).aestronglyMeasurable
    · exact Eventually.of_forall fun y=>Eventually.of_forall fun a=>(hM a y).2
    · exact integrable_const M
    · exact Eventually.of_forall fun a=>((hC a).fderiv_right (m:=0) (by norm_num)).continuous.continuousAt
  refine ⟨?_,fun x=>(he x).fderiv⟩
  rw [contDiff_one_iff_fderiv,hDeq]
  exact ⟨fun x=>(he x).differentiableAt,hcont⟩

end

end ChaosF.Proofs
