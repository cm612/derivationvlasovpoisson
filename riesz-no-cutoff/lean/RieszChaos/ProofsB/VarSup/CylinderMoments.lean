module

public import RieszChaos.ProofsB.VarSup.CylinderData
public import RieszChaos.ProofsB.VarSup.FractionFull

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory

namespace RieszChaos.ProofsB

/-- A finite vector of centered tests is square-integrable, with covariance equal
to the Gram matrix of its L² representatives. -/
theorem varSup_cylinder_moments {μ : Measure Phase} [IsProbabilityMeasure μ] {d : ℕ}
    (a : Fin d → VarSupTest μ) :
    MemLp (varSupVec a) 2 μ ∧ (∫ z, varSupVec a z ∂μ) = 0 ∧
      ∀ i j, cov[(varSupVec a · i), (varSupVec a · j); μ] = varSupTestGram a i j := by
  have hmem : MemLp (varSupVec a) 2 μ := MemLp.of_eval_piLp fun i => (a i).mem
  refine ⟨hmem, ?_, ?_⟩
  · apply PiLp.ext
    intro i
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    change L (∫ z, varSupVec a z ∂μ) = 0
    rw [← L.integral_comp_comm (hmem.integrable (by norm_num))]
    exact (a i).mean
  · intro i j
    change cov[(a i).g, (a j).g; μ] = ⟪(a i).x, (a j).x⟫_ℝ
    rw [covariance_eq_sub (a i).mem (a j).mem, (a i).mean, zero_mul, sub_zero, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(a i).mem.coeFn_toLp, (a j).mem.coeFn_toLp] with z hi hj
    change (a i).g z * (a j).g z = ⟪(a i).mem.toLp (a i).g z, (a j).mem.toLp (a j).g z⟫_ℝ
    rw [hi, hj]
    simp [mul_comm]

/-- The L² representative of a centered test lies in the kernel of the integral. -/
theorem varSup_cylinder_centred {μ : Measure Phase} [IsFiniteMeasure μ] (a : VarSupTest μ) :
    integralCLM₂ μ a.x = 0 := by
  rw [integralCLM₂_apply, ← a.mean]
  exact integral_congr_ae a.mem.coeFn_toLp

end RieszChaos.ProofsB
