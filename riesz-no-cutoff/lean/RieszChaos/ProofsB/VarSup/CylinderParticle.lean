module

public import RieszChaos.ProofsB.VarSup.CylinderData
public import RieszChaos.ProofsB.VarSup.ProjectionFlow
public import RieszChaos.ProofsB.VarSup.ProjectionRatio

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators

namespace RieszChaos.ProofsB

/-- The truncated likelihood-weighted cylinder integral is bounded above by
the cylinder integral under the product law. -/
theorem varSup_cylinder_particle {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) (n : ℕ)
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) (K : ℝ) :
    (∫ z : Config n, min (Real.exp (-pathLogRatio (P.S n) f (f 0) t z) *
      H (P.sample a t z)) K ∂initialProductLaw (f 0) n) ≤
    ∫ z : Config n, H ((Real.sqrt n)⁻¹ •
      ∑ i, varSupVec a (backwardCharacteristic P.D.Φ t (z i))) ∂productLaw f t n := by
  let μ := initialProductLaw (f 0) n
  let L (z : Config n) := Real.exp (-pathLogRatio (P.S n) f (f 0) t z)
  let w (z : Config n) := ENNReal.ofReal (L z)
  let G := μ.withDensity w
  let X (z : Config n) := (Real.sqrt n)⁻¹ •
    ∑ i, varSupVec a (backwardCharacteristic P.D.Φ t (z i))
  let B (z : Config n) := H (X (P.S n t z))
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_initialProductLaw_of_base hf n
  let _ : IsProbabilityMeasure G :=
    (varSup_projection_flow hf P.D (P.hS n) ht t 0 (Nat.zero_le n)).1
  have hw : AEMeasurable w μ :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (varSup_projection_log hf (P.hS n) ht).neg)
      |>.aemeasurable
  have hwfin (z : Config n) : w z < ∞ := ENNReal.ofReal_lt_top
  have hback : Measurable (backwardCharacteristic P.D.Φ t) :=
    (P.D.frame.pushes_measure_backward t ht).measurable
  have hX : Measurable X := by
    have ha := varSup_vec_measurable a
    dsimp [X]
    fun_prop
  have hHX : Measurable (fun z => H (X z)) := H.continuous.measurable.comp hX
  have hB : Measurable B := hHX.comp ((P.hS n).measurable t)
  have hi : Integrable B G :=
    (integrable_const ‖H‖).mono' hB.aestronglyMeasurable
      (Eventually.of_forall fun z => H.norm_coe_le_norm (X (P.S n t z)))
  have he (z : Config n) : (w z).toReal • B z = L z * B z := by
    change (ENNReal.ofReal (L z)).toReal • B z = L z * B z
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hprod : Integrable (fun z => L z * B z) μ := by
    simpa only [he] using
      (integrable_withDensity_iff_integrable_smul₀' hw (Eventually.of_forall hwfin)).mp hi
  have hweight : (∫ z, B z ∂G) = ∫ z, L z * B z ∂μ := by
    simpa only [he] using
      (integral_withDensity_eq_integral_toReal_smul₀ hw (Eventually.of_forall hwfin) B)
  have hmap : G.map (P.S n t) = productLaw f t n := varSup_likelihood_law hf (P.hS n) ht
  have hInt : (∫ z, H (X z) ∂productLaw f t n) = ∫ z, B z ∂G := by
    rw [← hmap, integral_map ((P.hS n).measurable t).aemeasurable hHX.aestronglyMeasurable]
  change (∫ z, min (L z * B z) K ∂μ) ≤ ∫ z, H (X z) ∂productLaw f t n
  rw [hInt, hweight]
  exact integral_mono (hprod.inf (integrable_const K)) hprod (fun z => min_le_left _ _)

end RieszChaos.ProofsB
