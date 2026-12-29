module

public import RieszChaos.ProofsB.VarSup.CylinderDirection
public import RieszChaos.ProofsB.VarSup.ShiftFixes

@[expose] public section

open MeasureTheory
open scoped InnerProduct

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- All nonzero spectral directions in the endpoint likelihood are centered. -/
theorem varSup_cylinder_eigen (P : VarSupExperiment hf) (u : processTimeInterval T) :
    letI := P.D.finiteMeasure
    let res := P.res u (mem_profileTimeInterval_of_mem_processTimeInterval u.2)
    ∀ i, res.lam i ≠ 0 → integralCLM₂ (vlasovMeasure f 0) (res.b i) = 0 := by
  let _ := P.D.finiteMeasure
  intro res i hi
  let μ := vlasovMeasure f 0
  have hu : (u : ℝ) ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval u.2
  have hzero : integralCLM₂ μ (A_t P.D.Ufam u (res.b i)) = 0 := by
    change integralCLM₂ μ
      (((P.D.Ufam u 0)†) (P.D.Ufam u 0 (res.b i)) - res.b i) = 0
    rw [map_sub, P.D.adjoint_preserves_average u hu, P.D.preserves_average u hu, sub_self]
  rw [res.eigen i, map_smul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hi

/-- Each nonzero spectral coordinate is an almost-sure limit of smooth
cylinders in the observations at any endpoint. -/
theorem varSup_cylinder_eigen_approx (P : VarSupExperiment hf) (u v : processTimeInterval T) :
    letI := P.W.mΩ
    let res := P.res u (mem_profileTimeInterval_of_mem_processTimeInterval u.2)
    ∀ i, res.lam i ≠ 0 →
      VarSupApprox P.W.μ (fun a : VarSupTest (vlasovMeasure f 0) => P.Y v a.x) (P.W.W (res.b i)) := by
  let _ := P.W.mΩ
  intro res i hi
  exact varSup_cylinder_direction P v (res.b i) (varSup_cylinder_eigen P u i hi)

end RieszChaos.ProofsB
