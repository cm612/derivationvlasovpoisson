module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Truncating a normalized likelihood bounds probabilities of the same
event in both directions. -/
theorem varSup_likelihood_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → ℝ} (hu : AEMeasurable u μ)
    (hprob : IsProbabilityMeasure
      (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-u z)))))
    {A : Set Ω} (hA : MeasurableSet A) {K : ℝ} (hK : 0 < K) :
    let ν := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-u z)))
    ν.real A ≤ K*μ.real A + (1 - ∫ z, min (Real.exp (-u z)) K ∂μ) ∧
      μ.real A ≤ K*ν.real A + (1 - ∫ z, min (K * Real.exp (-u z)) 1 ∂μ) := by
  let L (z : Ω) := Real.exp (-u z)
  let ν := μ.withDensity (fun z => ENNReal.ofReal (L z))
  let _ : IsProbabilityMeasure ν := hprob
  have hL0 (z : Ω) : 0 ≤ L z := (Real.exp_pos _).le
  have hLm : AEMeasurable L μ := Real.continuous_exp.measurable.comp_aemeasurable hu.neg
  have hLi : Integrable L μ := by
    refine ⟨hLm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hL0)]
    rw [← Measure.restrict_univ (μ := μ), ← withDensity_apply _ MeasurableSet.univ,
      measure_univ]
    exact ENNReal.one_lt_top
  have hLset (S : Set Ω) (hS : MeasurableSet S) : (∫ z in S, L z ∂μ) = ν.real S := by
    rw [show ν.real S = (∫⁻ z in S, ENNReal.ofReal (L z) ∂μ).toReal from
      withDensity_real_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hLi.integrableOn (Eventually.of_forall hL0),
      ENNReal.toReal_ofReal (integral_nonneg hL0)]
  let F (z : Ω) := min (L z) K
  let G (z : Ω) := min (K * L z) 1
  have hFi : Integrable F μ := by
    refine (integrable_const K).mono' (hLm.min aemeasurable_const).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hL0 z) hK.le)]
      exact min_le_right _ _
  have hGi : Integrable G μ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((aemeasurable_const.mul hLm).min aemeasurable_const).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (mul_nonneg hK.le (hL0 z)) zero_le_one)]
      exact min_le_right _ _
  have hFA : (∫ z in A, F z ∂μ) ≤ K * μ.real A := by
    calc
      _ ≤ ∫ _z in A, K ∂μ := integral_mono hFi.integrableOn (integrable_const K)
        (fun _ => min_le_right _ _)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hFc : (∫ z in Aᶜ, F z ∂μ) ≤ 1 - ν.real A := by
    calc
      _ ≤ ∫ z in Aᶜ, L z ∂μ := integral_mono hFi.integrableOn hLi.integrableOn
        (fun _ => min_le_left _ _)
      _ = _ := by rw [hLset _ hA.compl, probReal_compl_eq_one_sub hA]
  have hGA : (∫ z in A, G z ∂μ) ≤ K * ν.real A := by
    calc
      _ ≤ ∫ z in A, K * L z ∂μ := integral_mono hGi.integrableOn
        (hLi.integrableOn.const_mul K) (fun _ => min_le_left _ _)
      _ = _ := by rw [integral_const_mul, hLset _ hA]
  have hGc : (∫ z in Aᶜ, G z ∂μ) ≤ 1 - μ.real A := by
    calc
      _ ≤ ∫ _z in Aᶜ, (1 : ℝ) ∂μ := integral_mono hGi.integrableOn
        (integrable_const _) (fun _ => min_le_right _ _)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one, probReal_compl_eq_one_sub hA]
  change ν.real A ≤ K * μ.real A + (1 - ∫ z, F z ∂μ) ∧
    μ.real A ≤ K * ν.real A + (1 - ∫ z, G z ∂μ)
  constructor
  · rw [← integral_add_compl hA hFi]
    linarith
  · rw [← integral_add_compl hA hGi]
    linarith

end RieszChaos.ProofsB
