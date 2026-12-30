module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped ENNReal

/-- The overlap integral controls the error on each measurable event after
weighting the density measure by an integrable observable. -/
theorem varSup_projection_ratio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (L : Ω → ℝ) (hL : AEMeasurable L μ)
    (hn : ∀ z, 0 ≤ L z) (H : Ω → ℝ)
    (hi : Integrable H (μ.withDensity (fun z => ENNReal.ofReal (L z))))
    (A : Set Ω) (hA : MeasurableSet A) :
    let ν := μ.withDensity (fun z => ENNReal.ofReal (L z))
    |μ.real A - ∫ z in A, H z ∂ν| ≤
      1 + (∫ z, H z ∂ν) - 2 * ∫ z, min 1 (L z * H z) ∂μ := by
  intro ν
  let w (z : Ω) := ENNReal.ofReal (L z)
  let P (z : Ω) := L z * H z
  have hw : AEMeasurable w μ := hL.ennreal_ofReal
  have hwfin (z : Ω) : w z < ∞ := ENNReal.ofReal_lt_top
  have hP : Integrable P μ := by
    have hh := (integrable_withDensity_iff_integrable_smul₀' hw
      (Eventually.of_forall hwfin)).mp hi
    simpa only [w, ENNReal.toReal_ofReal (hn _), smul_eq_mul, P] using hh
  have hset : (∫ z in A, H z ∂ν) = ∫ z in A, P z ∂μ := by
    have hh := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (hw.mono_measure Measure.restrict_le_self) (Eventually.of_forall hwfin) H hA
    simpa only [ν, w, ENNReal.toReal_ofReal (hn _), smul_eq_mul, P] using hh
  have hwhole : (∫ z, H z ∂ν) = ∫ z, P z ∂μ := by
    have hh := integral_withDensity_eq_integral_toReal_smul₀ hw
      (Eventually.of_forall hwfin) H
    simpa only [ν, w, ENNReal.toReal_ofReal (hn _), smul_eq_mul, P] using hh
  have hOne : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hMin : Integrable (fun z => min 1 (P z)) μ := hOne.inf hP
  have hAbs (z : Ω) : |1 - P z| = 1 + P z - 2 * min 1 (P z) := by
    rcases le_total (P z) 1 with hz | hz
    · rw [abs_of_nonneg (sub_nonneg.mpr hz), min_eq_right hz]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hz), min_eq_left hz]
      ring
  calc
    _ = |∫ z in A, (1 - P z) ∂μ| := by
      rw [hset, integral_sub hOne.integrableOn hP.integrableOn, setIntegral_const,
        smul_eq_mul, mul_one]
    _ ≤ ∫ z in A, |1 - P z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, |1 - P z| ∂μ :=
      setIntegral_le_integral (hOne.sub hP).abs (Eventually.of_forall fun _ => abs_nonneg _)
    _ = _ := by
      simp_rw [hAbs]
      have hp : Integrable (fun z => 1 + P z) μ := hOne.add hP
      rw [integral_sub hp (hMin.const_mul 2)]
      have he : (∫ z, 1 + P z ∂μ) = (∫ _ : Ω, (1 : ℝ) ∂μ) + ∫ z, P z ∂μ :=
        integral_add hOne hP
      rw [he, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hwhole]

end RieszChaos.ProofsB
