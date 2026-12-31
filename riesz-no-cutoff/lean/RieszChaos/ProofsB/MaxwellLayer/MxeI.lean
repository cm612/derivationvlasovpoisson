module

public import RieszChaos.ProofsB.MaxwellLayer.MxeH

/-! # The double mean along the characteristics, and push-forward identities

The double mean of `Y` along the characteristics is differentiable within the interval, and
integrals of kernels against the time-`s` density are integrals of their Lagrangian pull-backs
against the initial density. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- The double mean of `Y` along the characteristics: its derivative within the interval. -/
theorem mxe_double_hasDerivWithin {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    HasDerivWithinAt
      (fun u => ∫ p : Phase × Phase, Y χ τ r (position (Φ u 0 p.1) - position (Φ u 0 p.2))
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      (∫ p : Phase × Phase, ⟪gradient (Y χ τ r) (position (Φ s 0 p.1) - position (Φ s 0 p.2)),
        velocity (Φ s 0 p.1) - velocity (Φ s 0 p.2)⟫_ℝ
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      (profileTimeInterval T) s := by
  haveI := mxe_prob_zero h
  obtain ⟨Cg, hCg0, hCg⟩ := mxe_gradient_Y_bound hχ hτ hr hrτ
  obtain ⟨E, hE0, hE⟩ := mxe_vel_bound hΦ h
  have hmp : ∀ t ∈ profileTimeInterval T, Measurable (fun z : Phase => Φ t 0 z) :=
    fun t ht => (hΦ.pushes_measure t ht).measurable
  have hPm : ∀ t ∈ profileTimeInterval T, Measurable (fun z : Phase => position (Φ t 0 z)) :=
    fun t ht => measurable_fst.comp (hmp t ht)
  have hVm : ∀ t ∈ profileTimeInterval T, Measurable (fun z : Phase => velocity (Φ t 0 z)) :=
    fun t ht => measurable_snd.comp (hmp t ht)
  have hYc : Continuous (Y χ τ r) := (mxe_Y_contDiff hχ hτ hr hrτ).continuous
  have hv1 : Integrable (fun p : Phase × Phase => ‖velocity p.1‖)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (mxe_vel_integrable h).comp_fst _
  have hv2 : Integrable (fun p : Phase × Phase => ‖velocity p.2‖)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (mxe_vel_integrable h).comp_snd _
  refine mxe_hasDerivWithinAt_integral (μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0))
    (g := fun u p => Y χ τ r (position (Φ u 0 p.1) - position (Φ u 0 p.2)))
    (g' := fun t p => ⟪gradient (Y χ τ r) (position (Φ t 0 p.1) - position (Φ t 0 p.2)),
      velocity (Φ t 0 p.1) - velocity (Φ t 0 p.2)⟫_ℝ)
    (mxe_convex_interval T) hs ?_ ?_ ?_
    (fun p => Cg * ((2 * E + ‖velocity p.1‖) + ‖velocity p.2‖))
    (((integrable_const (2 * E)).add hv1 |>.add hv2).const_mul Cg) ?_
  · intro t ht
    have hm1 : Measurable (fun p : Phase × Phase => position (Φ t 0 p.1)) :=
      (hPm t ht).comp measurable_fst
    have hm2 : Measurable (fun p : Phase × Phase => position (Φ t 0 p.2)) :=
      (hPm t ht).comp measurable_snd
    refine (integrable_const r⁻¹).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (hYc.measurable.comp (hm1.sub hm2)).aestronglyMeasurable
    · have := mxe_Y_abs_le hχ hτ hr hrτ
        (position (Φ t 0 p.1) - position (Φ t 0 p.2))
      simpa [Real.norm_eq_abs] using this
  · intro p t ht
    exact mxe_Y_pair_hasDerivWithin hχ hτ hr hrτ
      (a := fun u => position (Φ u 0 p.1)) (b := fun u => position (Φ u 0 p.2))
      (α := fun u => velocity (Φ u 0 p.1)) (β := fun u => velocity (Φ u 0 p.2))
      (mxe_pos_hasDerivWithin hΦ ht h p.1) (mxe_pos_hasDerivWithin hΦ ht h p.2)
  · intro t ht
    have hm1 : Measurable (fun p : Phase × Phase => position (Φ t 0 p.1) - position (Φ t 0 p.2)) :=
      (hPm t ht).comp measurable_fst |>.sub ((hPm t ht).comp measurable_snd)
    have hm2 : Measurable (fun p : Phase × Phase => velocity (Φ t 0 p.1) - velocity (Φ t 0 p.2)) :=
      (hVm t ht).comp measurable_fst |>.sub ((hVm t ht).comp measurable_snd)
    exact (Measurable.inner (𝕜 := ℝ) (mxe_gradient_comp_measurable hχ hτ hr hrτ hm1) hm2)
      |>.aestronglyMeasurable
  · intro t ht p
    have h1 := norm_inner_le_norm (𝕜 := ℝ) (gradient (Y χ τ r)
      (position (Φ t 0 p.1) - position (Φ t 0 p.2)))
      (velocity (Φ t 0 p.1) - velocity (Φ t 0 p.2))
    have h2 := hCg (position (Φ t 0 p.1) - position (Φ t 0 p.2))
    have h3 := norm_sub_le (velocity (Φ t 0 p.1)) (velocity (Φ t 0 p.2))
    have h4 := hE t ht p.1
    have h5 := hE t ht p.2
    calc ‖⟪gradient (Y χ τ r) (position (Φ t 0 p.1) - position (Φ t 0 p.2)),
          velocity (Φ t 0 p.1) - velocity (Φ t 0 p.2)⟫_ℝ‖
        ≤ ‖gradient (Y χ τ r) (position (Φ t 0 p.1) - position (Φ t 0 p.2))‖ *
          ‖velocity (Φ t 0 p.1) - velocity (Φ t 0 p.2)‖ := h1
      _ ≤ Cg * ‖velocity (Φ t 0 p.1) - velocity (Φ t 0 p.2)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ Cg * ((2 * E + ‖velocity p.1‖) + ‖velocity p.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hCg0

/-- Push-forward of a continuous kernel: the mean at time `t` is the Lagrangian mean. -/
theorem mxe_pf_single {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {k : Phase → Phase → ℝ} (hk : Continuous (fun p : Phase × Phase => k p.1 p.2)) (z : Phase) :
    ∫ w, k z w ∂(vlasovMeasure f t) = ∫ w, k z (Φ t 0 w) ∂(vlasovMeasure f 0) := by
  have hmp := hΦ.pushes_measure t ht
  have hc : Continuous (fun w : Phase => k z w) :=
    hk.comp (continuous_const.prodMk continuous_id)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]

/-- Push-forward of a continuous kernel against the product of the time-`t` density. -/
theorem mxe_pf_double {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {k : Phase → Phase → ℝ} (hk : Continuous (fun p : Phase × Phase => k p.1 p.2))
    (hint : Integrable (fun p : Phase × Phase => k (Φ t 0 p.1) (Φ t 0 p.2))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :
    ∫ z, (∫ w, k z w ∂(vlasovMeasure f t)) ∂(vlasovMeasure f t) =
      ∫ p : Phase × Phase, k (Φ t 0 p.1) (Φ t 0 p.2)
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hmp := hΦ.pushes_measure t ht
  have hm : MeasurePreserving (Prod.map (Φ t 0) (Φ t 0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) := hmp.prod hmp
  have hintt : Integrable (fun p : Phase × Phase => k p.1 p.2)
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
    rw [← hm.map_eq, integrable_map_measure hk.aestronglyMeasurable
      hm.measurable.aemeasurable]
    exact hint
  calc ∫ z, (∫ w, k z w ∂(vlasovMeasure f t)) ∂(vlasovMeasure f t)
      = ∫ p : Phase × Phase, k p.1 p.2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
        (integral_prod (fun p : Phase × Phase => k p.1 p.2) hintt).symm
    _ = ∫ p : Phase × Phase, k (Φ t 0 p.1) (Φ t 0 p.2)
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hk.aestronglyMeasurable]
      rfl

/-- The kernel `ker velocity (gradient Y)` is continuous. -/
theorem mxe_ker_continuous {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) :
    Continuous (fun p : Phase × Phase => ker velocity (gradient (Y χ τ r)) p.1 p.2) := by
  unfold ker
  have h1 : Continuous (fun p : Phase × Phase => velocity p.1 - velocity p.2) :=
    (continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)
  have h2 : Continuous (fun p : Phase × Phase =>
      gradient (Y χ τ r) (position p.1 - position p.2)) :=
    (mxe_gradient_continuous hχ hτ hr hrτ).comp
      ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))
  exact Continuous.inner h1 h2

/-- The kernel `ker velocity (gradient Y)` is symmetric. -/
theorem mxe_ker_symm {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) (z w : Phase) :
    ker velocity (gradient (Y χ τ r)) z w = ker velocity (gradient (Y χ τ r)) w z := by
  unfold ker
  have hneg : position w - position z = -(position z - position w) := (neg_sub _ _).symm
  rw [hneg, mxe_gradient_Y_odd hχ hτ hr hrτ, inner_neg_right,
    show velocity w - velocity z = -(velocity z - velocity w) from (neg_sub _ _).symm,
    inner_neg_left, neg_neg]

end ProofsB.Mxw
end RieszChaos
