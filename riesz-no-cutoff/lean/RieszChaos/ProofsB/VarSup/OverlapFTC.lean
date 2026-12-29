module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- Integrating the fundamental theorem of calculus along almost every path
bounds the expected absolute increment by the time length times the derivative bound. -/
theorem varSup_overlap_ftc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T s t C : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hC : 0 ≤ C) (F G : ℝ → Ω → ℝ) (hm : Measurable (Function.uncurry G))
    (hc : ∀ᵐ z ∂μ, ContinuousOn (fun r => F r z) (Icc 0 T))
    (hd : ∀ᵐ z ∂μ, ∀ r ∈ Ioo 0 T, HasDerivAt (fun x => F x z) (G r z) r)
    (hb : ∀ r ∈ Ioo 0 T, Integrable (G r) μ ∧ (∫ z, |G r z| ∂μ) ≤ C) :
    Integrable (fun z => F t z - F s z) μ ∧
      (∫ z, |F t z - F s z| ∂μ) ≤ (t-s)*C := by
  let ν := (volume : Measure ℝ).restrict (Ioo s t)
  have hr : ∀ᵐ r ∂ν, r ∈ Ioo 0 T :=
    (ae_restrict_mem measurableSet_Ioo).mono (Ioo_subset_Ioo hs ht)
  have hmG : AEStronglyMeasurable (Function.uncurry G) (ν.prod μ) :=
    hm.aestronglyMeasurable
  have hbound : ∀ᵐ r ∂ν, (∫ z, ‖G r z‖ ∂μ) ≤ C := hr.mono fun r h =>
    by simpa only [Real.norm_eq_abs] using (hb r h).2
  have ha : Integrable (fun r => ∫ z, ‖G r z‖ ∂μ) ν := by
    refine (integrable_const C).mono hmG.norm.integral_prod_right' ?_
    filter_upwards [hbound] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Real.norm_of_nonneg hC]
    exact hr
  have hi : Integrable (Function.uncurry G) (ν.prod μ) :=
    (integrable_prod_iff hmG).mpr ⟨hr.mono (fun r h => (hb r h).1), ha⟩
  have hν : ν = (volume : Measure ℝ).restrict (Ioc s t) := restrict_Ioo_eq_restrict_Ioc
  have hftc : ∀ᵐ z ∂μ, (∫ r, G r z ∂ν) = F t z - F s z := by
    filter_upwards [hc, hd, hi.prod_left_ae] with z hcz hdz hiz
    have hint : IntervalIntegrable (fun r => G r z) volume s t := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      rw [IntegrableOn, ← hν]
      exact hiz
    rw [hν, ← intervalIntegral.integral_of_le hst]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (hcz.mono (Icc_subset_Icc hs ht)) (fun r h => hdz r (Ioo_subset_Ioo hs ht h)) hint
  have hf : Integrable (fun z => F t z - F s z) μ := hi.integral_prod_right.congr hftc
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ z, ∫ r, ‖G r z‖ ∂ν ∂μ := by
      apply integral_mono_ae hf.abs hi.integral_norm_prod_right
      filter_upwards [hftc] with z hz
      rw [← hz, ← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ = ∫ r, ∫ z, ‖G r z‖ ∂μ ∂ν := by
      exact (integral_prod_symm _ hi.norm).symm.trans (integral_prod _ hi.norm)
    _ ≤ ∫ _ : ℝ, C ∂ν := integral_mono_ae ha (integrable_const C) hbound
    _ = (t-s)*C := by
      rw [integral_const, smul_eq_mul, measureReal_def]
      simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

end RieszChaos.ProofsB
