module

public import RieszChaos.ProofsB.VarSup.FractionLimit
public import RieszChaos.ProofsB.VarSup.CylinderMoments

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace RieszChaos.ProofsB

/-- For smooth centred cylinder tests, both the retained-block excess and the
full sample expectation converge to their Gaussian counterparts. -/
theorem varSup_fraction_cylinder {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop) {p : ℝ}
    (hp : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 p))
    (hk : ∀ n, k n ≤ N n) (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    let M (n l : ℕ) := (initialProductLaw (f 0) l).map
      (fun z => (Real.sqrt (N n))⁻¹ • ∑ i, varSupVec a (z i))
    let G (r : ℝ) := (multivariateGaussian 0 (varSupTestGram a)).map (fun x => Real.sqrt r • x)
    let J (ρ η : Measure (EuclideanSpace ℝ (Fin d))) :=
      ∫ u, max ((∫ v, H (u+v) ∂η) - 1) 0 ∂ρ
    Tendsto (fun n => J (M n (k n)) (M n (N n-k n))) atTop (𝓝 (J (G p) (G (1-p)))) ∧
      Tendsto (fun n => ∫ z, H z ∂M n (N n)) atTop
        (𝓝 (∫ z, H z ∂multivariateGaussian 0 (varSupTestGram a))) := by
  intro M G J
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  have ha := varSup_vec_measurable a
  obtain ⟨ha₂, hz, hc⟩ := varSup_cylinder_moments a
  refine ⟨varSup_fraction_limit _ ha ha₂ hz _ hc hN hp hk H, ?_⟩
  refine (varSup_fraction_full _ ha ha₂ hz _ hc hN H).congr' ?_
  refine Eventually.of_forall fun n => ?_
  let U (z : Config (N n)) := (Real.sqrt (N n))⁻¹ • ∑ i, varSupVec a (z i)
  have hU : Measurable U := by
    unfold U
    fun_prop
  change (∫ z, H (U z) ∂initialProductLaw (f 0) (N n)) =
    ∫ z, H z ∂(initialProductLaw (f 0) (N n)).map U
  exact (integral_map hU.aemeasurable H.continuous.aestronglyMeasurable).symm

end RieszChaos.ProofsB
