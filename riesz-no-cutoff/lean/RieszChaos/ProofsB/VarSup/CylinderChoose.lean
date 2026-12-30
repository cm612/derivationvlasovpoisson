module

public import RieszChaos.ProofsB.VarSup.CylinderDensity
public import RieszChaos.ProofsB.VarSup.CylinderError
public import RieszChaos.ProofsB.VarSup.ProjectionCut

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace RieszChaos.ProofsB

/-- A nonnegative bounded cylinder and a finite overlap cutoff make the
endpoint likelihood approximation error arbitrarily small. -/
theorem varSup_cylinder_choose {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) (h : P.Joint) (u v : processTimeInterval T)
    {ε : ℝ} (hε : 0 < ε) :
    letI := P.W.mΩ
    ∃ (d : ℕ) (a : Fin d → VarSupTest (vlasovMeasure f 0))
      (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ),
      (∀ x, 0 ≤ H x) ∧ ∃ K : ℝ, 0 < K ∧
        1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
          2 * (∫ z, min (min (Real.exp (-P.logL u z))
            (Real.exp (-P.logL v z) * H (P.field a v z))) K ∂P.W.μ) < ε := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := (varSup_cylinder_tilt P v).2.2.2
  have hmeas (a : VarSupTest (vlasovMeasure f 0)) : Measurable (P.Y v a.x) :=
    P.W.isonormal.measurable_coord _
  obtain ⟨d, a, H, hH, hnear⟩ := varSup_cylinder_density hmeas
    (varSup_cylinder_ratio P u v) (varSup_cylinder_exp_ratio P u v) (half_pos hε)
  let L (z : P.W.Ω) := Real.exp (-P.logL u z)
  let G (z : P.W.Ω) := Real.exp (-P.logL v z) * H (P.field a v z)
  let X (z : P.W.Ω) := min (L z) (G z)
  have hLi : Integrable L P.W.μ := (varSup_cylinder_tilt P u).2.1
  have hGi : Integrable G P.W.μ :=
    (varSup_cylinder_integral P v (P.field a v) (varSup_cylinder_field_meas P a v) H).1
  have hXi : Integrable X P.W.μ := hLi.inf hGi
  have hX0 (z : P.W.Ω) : 0 ≤ X z :=
    le_min (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hH _))
  obtain ⟨K, hK, hcut⟩ := varSup_projection_cut hXi hX0 (by positivity : 0 < ε / 4)
  change (∫ z, |Real.exp (P.logL v z - P.logL u z) - H (P.field a v z)| ∂P.tilt v) <
    ε / 2 at hnear
  rw [varSup_cylinder_error P h u v a H] at hnear
  change 1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
    2 * (∫ z, X z ∂P.W.μ) < ε / 2 at hnear
  refine ⟨d, a, H, hH, K, hK, ?_⟩
  change 1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
    2 * (∫ z, min (X z) K ∂P.W.μ) < ε
  linarith

end RieszChaos.ProofsB
