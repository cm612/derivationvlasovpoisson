module
public import RepulsiveChaos.Likelihood.Outer.NearConfidence

/-! A08: convert exceptional lengths into integral error without
treating the stopped product law as an independent sample. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

theorem outer_integral_exception {t M e : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) (he : 0 ≤ e)
    (F H : ℝ → ℝ) (hF : IntegrableOn F (Icc 0 t) volume)
    (hH : IntegrableOn H (Icc 0 t) volume)
    (A : Set ℝ) (hA : MeasurableSet A) (hAs : A ⊆ Icc 0 t)
    (hvol : volume A ≤ ENNReal.ofReal e)
    (hH0 : ∀ u ∈ Icc 0 t, 0 ≤ H u)
    (hgood : ∀ u ∈ Icc 0 t, u ∉ A → |F u| ≤ H u)
    (hbad : ∀ u ∈ A, |F u| ≤ M) :
    |∫ u in Icc 0 t, F u| ≤ (∫ u in Icc 0 t, H u)+M*e := by
  let ν := volume.restrict (Icc 0 t)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  have hI : Integrable (A.indicator fun _ : ℝ => M) ν :=
    (integrable_const M).indicator hA
  have hpt : ∀ᵐ u ∂ν, |F u| ≤ H u+A.indicator (fun _ => M) u := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
    by_cases h : u ∈ A
    · rw [indicator_of_mem h]
      linarith only [hbad u h,hH0 u hu]
    · rw [indicator_of_notMem h,add_zero]
      exact hgood u hu h
  have hνA : ν.real A ≤ e := by
    rw [measureReal_def,Measure.restrict_apply hA,Set.inter_eq_left.mpr hAs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq (ENNReal.toReal_ofReal he)
  change |∫ u,F u ∂ν| ≤ (∫ u,H u ∂ν)+M*e
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u, ‖F u‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ u,H u+A.indicator (fun _ => M) u ∂ν :=
      integral_mono_ae hF.norm (hH.add hI) (by filter_upwards [hpt] with u hu; exact hu)
    _ = (∫ u,H u ∂ν)+ν.real A*M := by
      rw [integral_add hH hI,integral_indicator_const _ hA]; rfl
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_right hνA hM).trans_eq (mul_comm _ _))

end RepulsiveChaos
