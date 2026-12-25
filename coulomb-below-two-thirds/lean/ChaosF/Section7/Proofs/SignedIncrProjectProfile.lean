module
public import ChaosF.Section7.Proofs.SignedIncrCoreDerivative
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Positive half of the projected derivative envelope, scaled in
units of the core radius. -/
noncomputable def signedIncrProjHalf (v : ℝ) : ℝ :=
  (Ioc (0:ℝ) 1).indicator (fun u => u^(-sigmaStar)) v +
    (Ioi (1:ℝ)).indicator (fun u => u^(-(3:ℝ))) v

/-- At the single zero of a monotone projection allow a value of
infinity. The singular weight still has finite Lebesgue mass. -/
noncomputable def signedIncrProjProfile (v : ℝ) : ℝ≥0∞ :=
  if v=0 then ⊤ else ENNReal.ofReal (signedIncrProjHalf v+signedIncrProjHalf (-v))

theorem signed_incr_proj_half_nonneg (v : ℝ) : 0 ≤ signedIncrProjHalf v := by
  unfold signedIncrProjHalf
  apply add_nonneg
  · by_cases h : v∈Ioc (0:ℝ) 1
    · rw [indicator_of_mem h]; exact Real.rpow_nonneg h.1.le _
    · rw [indicator_of_notMem h]
  · by_cases h : v∈Ioi (1:ℝ)
    · rw [indicator_of_mem h]; exact Real.rpow_nonneg (zero_le_one.trans h.le) _
    · rw [indicator_of_notMem h]

theorem signed_incr_proj_half_integrable : Integrable signedIncrProjHalf volume := by
  have hσ : -1 < -sigmaStar := by norm_num [sigmaStar,eta]
  have hi : IntegrableOn (fun u : ℝ => u^(-sigmaStar)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hσ)
  have ho : IntegrableOn (fun u : ℝ => u^(-(3:ℝ))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hi).add
    ((integrable_indicator_iff measurableSet_Ioi).mpr ho)

theorem signed_incr_proj_profile_mass : (∫⁻ v,signedIncrProjProfile v) < ⊤ := by
  have hi := signed_incr_proj_half_integrable
  have hj : Integrable (fun v => signedIncrProjHalf (-v)) volume :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp
      hi.aestronglyMeasurable).2 hi
  have he : signedIncrProjProfile =ᵐ[(volume : Measure ℝ)]
      fun v => ENNReal.ofReal (signedIncrProjHalf v+signedIncrProjHalf (-v)) := by
    have hzero : ∀ᵐ v ∂(volume : Measure ℝ), v≠0 := by
      rw [ae_iff]
      simp
    filter_upwards [hzero] with v hv
    simp [signedIncrProjProfile,hv]
  rw [lintegral_congr_ae he]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun v =>
    add_nonneg (signed_incr_proj_half_nonneg v) (signed_incr_proj_half_nonneg (-v)))).mp
    (hi.add hj).hasFiniteIntegral

end ChaosF.S7
