module

public import RieszChaos.ProofsB.VarSup.CylinderData
public import RieszChaos.ProofsB.VarSup.LaplaceLimit
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The Gaussian log likelihood is measurable almost everywhere and defines
a probability tilt. -/
theorem varSup_cylinder_tilt (P : VarSupExperiment hf) (t : processTimeInterval T) :
    letI := P.W.mΩ
    AEMeasurable (P.logL t) P.W.μ ∧
      Integrable (fun z => Real.exp (-P.logL t z)) P.W.μ ∧
      (∫ z, Real.exp (-P.logL t z) ∂P.W.μ) = 1 ∧
      IsProbabilityMeasure (P.tilt t) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let res := P.res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2)
  have hChaos : AEMeasurable (secondChaos res P.W.W P.W.μ) P.W.μ :=
    (isSecondChaosLimit_secondChaos_of_isonormal res P.W.isonormal).1.aemeasurable
  have hlog : AEMeasurable (P.logL t) P.W.μ := by
    unfold VarSupExperiment.logL
    exact (aemeasurable_const.mul hChaos).add aemeasurable_const
  have hnorm :
      Integrable (fun z => Real.exp (-P.logL t z)) P.W.μ ∧
        (∫ z, Real.exp (-P.logL t z) ∂P.W.μ) = 1 :=
    varSup_laplace_normalized P.W.isonormal res
  refine ⟨hlog, hnorm.1, hnorm.2, ⟨?_⟩⟩
  rw [VarSupExperiment.tilt, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hnorm.1
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), hnorm.2, ENNReal.ofReal_one]

/-- A bounded continuous test under the Gaussian tilt equals its
likelihood-weighted integral under the original law. -/
theorem varSup_cylinder_integral (P : VarSupExperiment hf) (t : processTimeInterval T)
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    (X : P.W.Ω → E) (hX : letI := P.W.mΩ; Measurable X)
    (H : BoundedContinuousFunction E ℝ) :
    letI := P.W.mΩ
    Integrable (fun z => Real.exp (-P.logL t z) * H (X z)) P.W.μ ∧
      (∫ z, Real.exp (-P.logL t z) * H (X z) ∂P.W.μ) = ∫ z, H (X z) ∂P.tilt t := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  obtain ⟨hlog, _, _, hprob⟩ := varSup_cylinder_tilt P t
  let _ : IsProbabilityMeasure (P.tilt t) := hprob
  let W (z : P.W.Ω) := ENNReal.ofReal (Real.exp (-P.logL t z))
  let g (z : P.W.Ω) := H (X z)
  have hW : AEMeasurable W P.W.μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable hlog.neg).ennreal_ofReal
  have hWfin (z : P.W.Ω) : W z < ∞ := ENNReal.ofReal_lt_top
  have hg : Measurable g := H.continuous.measurable.comp hX
  have hi : Integrable g (P.tilt t) :=
    (integrable_const ‖H‖).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun z => H.norm_coe_le_norm (X z))
  have he (z : P.W.Ω) : (W z).toReal • g z = Real.exp (-P.logL t z) * H (X z) := by
    rw [show W z = ENNReal.ofReal (Real.exp (-P.logL t z)) from rfl,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hi' : Integrable (fun z => (W z).toReal • g z) P.W.μ :=
    (integrable_withDensity_iff_integrable_smul₀' hW (Eventually.of_forall hWfin)).mp hi
  have he' : (∫ z, g z ∂P.tilt t) = ∫ z, (W z).toReal • g z ∂P.W.μ :=
    integral_withDensity_eq_integral_toReal_smul₀ hW (Eventually.of_forall hWfin) g
  exact ⟨by simpa only [he] using hi', by simpa only [he] using he'.symm⟩

end RieszChaos.ProofsB
