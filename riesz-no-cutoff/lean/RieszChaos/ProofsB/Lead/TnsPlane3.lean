module

public import RieszChaos.ProofsB.Lead.TnsPlane2

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
namespace RieszChaos.ProofsB

lemma tns_int_inv_sq : ∫ u in Ioi (0 : ℝ), (1 + u) ^ (-2 : ℝ) = 1 := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ => -(1 + u)⁻¹) ((1 + x) ^ (-2 : ℝ)) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hne : (1 + x) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := (h1.inv hne).neg
    convert h2 using 1
    rw [tns_rpow_m2 (by linarith)]
    field_simp
  have hcont : ContinuousWithinAt (fun u : ℝ => -(1 + u)⁻¹) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.neg
    apply ContinuousAt.inv₀ (by fun_prop) (by norm_num)
  have hlim : Tendsto (fun u : ℝ => -(1 + u)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
      tendsto_id)).neg
    simpa using h
  have := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv tns_one_dim_int hlim
  rw [this]
  norm_num

lemma tns_ae_pos :
    ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
      0 < z.1 ∧ 0 < z.2 := by
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz
  exact ⟨hz.1, hz.2⟩

lemma tns_integrable_of_nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hm : AEStronglyMeasurable f ν) (hnn : 0 ≤ᵐ[ν] f)
    (hfin : ∫⁻ z, ENNReal.ofReal (f z) ∂ν < ∞) : Integrable f ν :=
  ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr hfin⟩

lemma tns_G_meas (p d : ℝ) : Measurable (fun z : ℝ × ℝ => tns_G p d z.1 z.2) := by
  unfold tns_G; fun_prop

lemma tns_Q_meas (p d : ℝ) : Measurable (fun z : ℝ × ℝ => tns_Q p d z.1 z.2) := by
  unfold tns_Q; fun_prop

lemma tns_lintegral_G {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    ∫⁻ z, ENNReal.ofReal (tns_G p d z.1 z.2)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
      = ∫⁻ u, ENNReal.ofReal (Real.Gamma p * (d ^ 2) ^ (-p) * (1 + u) ^ (-2 : ℝ))
        ∂(volume.restrict (Ioi (0 : ℝ))) := by
  rw [lintegral_prod _ (tns_G_meas p d).ennreal_ofReal.aemeasurable]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    rw [← ofReal_integral_eq_lintegral_ofReal (tns_G_int_s hp hd hu') ?_, tns_G_s_val hp hd hu']
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact tns_G_nonneg hs hu'
  · exact ((tns_G_meas p d).ennreal_ofReal).aemeasurable

lemma tns_lintegral_G_lt_top {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    ∫⁻ z, ENNReal.ofReal (tns_G p d z.1 z.2)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) < ∞ := by
  rw [tns_lintegral_G hp hd]
  have hi : Integrable (fun u : ℝ => Real.Gamma p * (d ^ 2) ^ (-p) * (1 + u) ^ (-2 : ℝ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    tns_one_dim_int.const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun u : ℝ => Real.Gamma p * (d ^ 2) ^ (-p) * (1 + u) ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    have : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
    have h2 : (0 : ℝ) ≤ (1 + u) ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h3 : (0 : ℝ) ≤ (d ^ 2) ^ (-p) := Real.rpow_nonneg (sq_nonneg d) _
    positivity
  exact (hasFiniteIntegral_iff_ofReal hnn).mp hi.2

lemma tns_G_integrable {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    Integrable (fun z : ℝ × ℝ => tns_G p d z.1 z.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine tns_integrable_of_nonneg (tns_G_meas p d).aestronglyMeasurable ?_
    (tns_lintegral_G_lt_top hp hd)
  filter_upwards [tns_ae_pos] with z hz
  exact tns_G_nonneg hz.1 hz.2

lemma tns_lintegral_Q {p d : ℝ} (hp : 0 < p) :
    ∫⁻ z, ENNReal.ofReal (tns_Q p d z.1 z.2)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
      = ∫⁻ z, ENNReal.ofReal (tns_G p d z.1 z.2)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [lintegral_prod _ (tns_Q_meas p d).ennreal_ofReal.aemeasurable,
    lintegral_prod _ (tns_G_meas p d).ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : (0 : ℝ) < s := hs
  have hQnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => tns_Q p d s t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tns_Q_nonneg hs' ht
  have hGnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun u => tns_G p d s u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact tns_G_nonneg hs' hu
  rw [← ofReal_integral_eq_lintegral_ofReal (tns_Q_slice_int hp hs') hQnn,
    tns_Q_slice_eq hs', ofReal_integral_eq_lintegral_ofReal (tns_G_int_u hp hs') hGnn]

lemma tns_Q_integrable {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    Integrable (fun z : ℝ × ℝ => tns_Q p d z.1 z.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine tns_integrable_of_nonneg (tns_Q_meas p d).aestronglyMeasurable ?_ ?_
  · filter_upwards [tns_ae_pos] with z hz
    exact tns_Q_nonneg hz.1 hz.2
  · rw [tns_lintegral_Q hp]
    exact tns_lintegral_G_lt_top hp hd

lemma tns_Q_value {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    ∫ z, tns_Q p d z.1 z.2
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
      = Real.Gamma p * (d ^ 2) ^ (-p) := by
  rw [integral_prod _ (tns_Q_integrable hp hd)]
  have h1 : ∫ s, ∫ t, tns_Q p d s t ∂(volume.restrict (Ioi (0 : ℝ)))
      ∂(volume.restrict (Ioi (0 : ℝ)))
      = ∫ s, ∫ u, tns_G p d s u ∂(volume.restrict (Ioi (0 : ℝ)))
        ∂(volume.restrict (Ioi (0 : ℝ))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact tns_Q_slice_eq (by exact hs)
  rw [h1, integral_integral_swap (tns_G_integrable hp hd)]
  have h2 : ∫ u, ∫ s, tns_G p d s u ∂(volume.restrict (Ioi (0 : ℝ)))
        ∂(volume.restrict (Ioi (0 : ℝ))) = ∫ u, Real.Gamma p * (d ^ 2) ^ (-p) * (1 + u) ^ (-2 : ℝ)
        ∂(volume.restrict (Ioi (0 : ℝ))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact tns_G_s_val hp hd (by exact hu)
  rw [h2, integral_const_mul, tns_int_inv_sq, mul_one]

end RieszChaos.ProofsB
