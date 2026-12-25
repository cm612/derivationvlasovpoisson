module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- Uniform prefix bound from a pointwise good-time bound, an everywhere
cap, and a relative exceptional length. No discretization in time or
velocity is needed. -/
theorem cur_receiver_bad_prefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→E) (a b h δ C M : ℝ) (hab : a≤b) (hh : 0≤h)
    (hlen : b-a≤h) (hδ : 0≤δ) (hC : 0≤C) (hM : 0≤M)
    (B : Set ℝ) (hBm : MeasurableSet B) (hB : volume (B∩Icc a b)≤ENNReal.ofReal (h*δ))
    (hcap : ∀ t∈Icc a b,‖f t‖≤M) (hgood : ∀ t∈Icc a b,t∉B→‖f t‖≤C) :
    ∀ t∈Icc a b,‖∫ u in a..t,f u‖≤h*(C+δ*M) := by
  intro t ht
  let I := Icc a t
  let ν := volume.restrict I
  have hsub : I⊆Icc a b := Icc_subset_Icc le_rfl ht.2
  have hν : ν.real univ=t-a := by
    unfold ν Measure.real I
    rw [Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
  have hνB : ν B≤ENNReal.ofReal (h*δ) := by
    unfold ν
    rw [Measure.restrict_apply hBm]
    exact (measure_mono (inter_subset_inter_right B hsub)).trans hB
  let g := fun u : ℝ=>C+B.indicator (fun _=>M) u
  have hgi : Integrable g ν := (integrable_const C).add ((integrable_const M).indicator hBm)
  have hdom : ∀ᵐ u ∂ν,‖f u‖≤g u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    unfold g
    by_cases h : u∈B
    · rw [indicator_of_mem h]; exact (hcap u (hsub hu)).trans (le_add_of_nonneg_left hC)
    · rw [indicator_of_notMem h,add_zero]; exact hgood u (hsub hu) h
  rw [intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
  refine (norm_integral_le_of_norm_le hgi hdom).trans ?_
  have hBR : ν.real B≤h*δ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hνB
    rwa [ENNReal.toReal_ofReal (mul_nonneg hh hδ)] at h
  unfold g
  rw [integral_add (integrable_const C) ((integrable_const M).indicator hBm),integral_const,smul_eq_mul,hν,
    integral_indicator hBm,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
  change (t-a)*C+ν.real B*M≤_
  nlinarith only [mul_le_mul_of_nonneg_right (show t-a≤h by linarith [ht.2]) hC,
    mul_le_mul_of_nonneg_right hBR hM]

end ChaosF.Proofs
