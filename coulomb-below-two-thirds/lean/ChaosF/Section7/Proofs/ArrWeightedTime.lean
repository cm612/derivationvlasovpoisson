module

public import ChaosF.Section2.Proofs.ImpNorms

/-! # Time integration of the weighted replacement envelope -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

theorem arr_weighted_time {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : ℝ → Ω → ℝ) {a b m C : ℝ} (hab : a ≤ b) (hm : 0 ≤ m)
    (hf : Measurable (Function.uncurry F))
    (hb : ∀ u ∈ Ioc a b, ∀ z, 0 ≤ F u z ∧ F u z ≤ m)
    (hc : ∀ u ∈ Ioc a b, (∫ z, (F u z)^2 ∂μ) ≤ C) :
    let G := fun z => ∫ u in a..b, F u z
    (∀ z, 0 ≤ G z ∧ G z ≤ (b-a)*m) ∧
      Integrable (fun z => (G z)^2) μ ∧
      (∫ z, (G z)^2 ∂μ) ≤ (b-a)^2*C := by
  simp only [intervalIntegral.integral_of_le hab]
  let ν := volume.restrict (Ioc a b)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  have hν : ν.real univ = b-a := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  let G := fun z => ∫ u, F u z ∂ν
  let H := fun z u => (F u z)^2
  have hsec (z : Ω) : Measurable (fun u => F u z) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hi (z : Ω) : Integrable (fun u => F u z) ν := by
    refine (integrable_const m).mono' (hsec z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with u hu
    rw [Real.norm_of_nonneg (hb u hu z).1]
    exact (hb u hu z).2
  have hi₂ (z : Ω) : Integrable (H z) ν := by
    refine (integrable_const (m^2)).mono' ((hsec z).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hb u hu z).1 (hb u hu z).2 2
  have hpoint (z : Ω) : 0 ≤ G z ∧ G z ≤ (b-a)*m := by
    constructor
    · apply integral_nonneg_of_ae
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => (hb u hu z).1
    · calc
        _ ≤ ∫ _u, m ∂ν := integral_mono_ae (hi z) (integrable_const _)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => (hb u hu z).2)
        _ = _ := by rw [integral_const, smul_eq_mul, hν]
  have hFm : Measurable (Function.uncurry (fun z u => F u z)) :=
    hf.comp (measurable_snd.prodMk measurable_fst)
  have hGm : Measurable G :=
    (hFm.stronglyMeasurable.integral_prod_right (ν := ν)).measurable
  have hGi : Integrable (fun z => (G z)^2) μ := by
    refine (integrable_const (((b-a)*m)^2)).mono' (hGm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hpoint z).1 (hpoint z).2 2
  have hH : Integrable (Function.uncurry H) (μ.prod ν) := by
    refine (integrable_const (m^2)).mono' (hFm.pow_const 2).aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hFm.pow_const 2).norm measurable_const)).mpr
    filter_upwards [] with z
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with u hu
    change ‖(F u z)^2‖ ≤ m^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hb u hu z).1 (hb u hu z).2 2
  have hcs (z : Ω) : (G z)^2 ≤ (b-a) * ∫ u, H z u ∂ν := by
    simpa only [G, H, hν] using im_cs_gen (fun u => F u z) (hi z) (hi₂ z)
  refine ⟨hpoint, hGi, ?_⟩
  change (∫ z, (G z)^2 ∂μ) ≤ _
  calc
    _ ≤ ∫ z, (b-a) * (∫ u, H z u ∂ν) ∂μ :=
      integral_mono hGi (hH.integral_prod_left.const_mul _) hcs
    _ = (b-a) * ∫ u, (∫ z, H z u ∂μ) ∂ν := by
      rw [integral_const_mul, integral_integral_swap hH]
    _ ≤ (b-a) * ∫ _u, C ∂ν :=
      mul_le_mul_of_nonneg_left
        (integral_mono_ae hH.integral_prod_right (integrable_const _)
          (ae_restrict_of_forall_mem measurableSet_Ioc hc)) (sub_nonneg.mpr hab)
    _ = _ := by rw [integral_const, smul_eq_mul, hν]; ring

end ChaosF.Proofs
