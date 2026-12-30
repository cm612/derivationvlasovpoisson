module

public import RieszChaos.ProofsB.S7.S7Core

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

/-- A density bound and a determinant lower bound give the measure
comparison for one finite-dimensional chart. -/
theorem cut_chart_map_le_of_det
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (vol : Measure E) [vol.IsAddHaarMeasure]
    {G : Set E} (hG : MeasurableSet G) {F : E → E} (hFmeas : Measurable F)
    {F' : E → E →L[ℝ] E} (hF : ∀ x ∈ G, HasFDerivWithinAt F (F' x) G x)
    (hinj : InjOn F G) {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hdet : ∀ x ∈ G, m ≤ |(F' x).det|) {g : E → ℝ} (hg : ∀ x ∈ G, g x ≤ M) :
    Measure.map F ((vol.withDensity (fun x => ENNReal.ofReal (g x))).restrict G) ≤
      ENNReal.ofReal (M / m) • vol := by
  refine Measure.le_intro fun B hB _ => ?_
  rw [Measure.map_apply hFmeas hB, Measure.restrict_apply (hFmeas hB),
    withDensity_apply _ ((hFmeas hB).inter hG), smul_apply, smul_eq_mul]
  have hsub : F ⁻¹' B ∩ G ⊆ G := inter_subset_right
  exact S7.lintegral_le_of_injOn_det_ge vol ((hFmeas hB).inter hG)
    (fun x hx => (hF x (hsub hx)).mono hsub) (hinj.mono hsub) hm hM
    (fun x hx => hdet x (hsub hx)) (fun x hx => hg x (hsub hx))
    (by rintro _ ⟨x, hx, rfl⟩; exact hx.1)

/-- If the fibre charts have a common density bound, the resulting joint
chart keeps the law of the retained seed coordinates. -/
theorem cut_chart_prod_le_of_fibers {S E E' : Type*}
    [MeasurableSpace S] [MeasurableSpace E] [MeasurableSpace E']
    (ν : Measure S) (vol : Measure E) (ρ : Measure E') [SFinite vol] [SFinite ρ]
    {G : Set (S × E)} (hG : MeasurableSet G) {F : S × E → E'} (hF : Measurable F)
    {C : ℝ≥0∞}
    (hfiber : ∀ s : S, (Measure.map (fun x => F (s,x)) (vol.restrict (Prod.mk s ⁻¹' G))) ≤ C • ρ) :
    Measure.map (fun p => (p.1, F p)) ((ν.prod vol).restrict G) ≤ C • ν.prod ρ := by
  let Y := fun p : S × E => (p.1, F p)
  have hY : Measurable Y := measurable_fst.prodMk hF
  refine Measure.le_intro fun B hB _ => ?_
  rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB),
    Measure.prod_apply ((hY hB).inter hG), smul_apply, smul_eq_mul,
    Measure.prod_apply hB, ← lintegral_const_mul _ (measurable_measure_prodMk_left hB)]
  refine lintegral_mono fun s => ?_
  have hsection : Measurable (Prod.mk s : E → S × E) := measurable_const.prodMk measurable_id
  have hsection' : Measurable (Prod.mk s : E' → S × E') := measurable_const.prodMk measurable_id
  have h := hfiber s (Prod.mk s ⁻¹' B)
  have hFs : Measurable (fun x => F (s,x)) := hF.comp hsection
  rw [Measure.map_apply hFs (hsection' hB),
    Measure.restrict_apply (hFs (hsection' hB)),
    smul_apply, smul_eq_mul] at h
  exact h

/-- On the segment between any two eligible preimages, a perturbation of
an invertible linear map with enough derivative margin is injective. -/
theorem cut_chart_injOn_of_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Set E} {F : E → E} {F' : E → E →L[ℝ] E} {L : E →L[ℝ] E}
    {c b : ℝ} (hcb : c < b) (hL : ∀ x, b * ‖x‖ ≤ ‖L x‖)
    (hseg : ∀ x ∈ G, ∀ y ∈ G, F x = F y → ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt F (F' z) (segment ℝ x y) z ∧ ‖F' z - L‖ ≤ c) :
    InjOn F G := by
  intro x hx y hy heq
  have hsub (z : E) (hz : z ∈ segment ℝ x y) :
      HasFDerivWithinAt (fun w => F w - L w) (F' z - L) (segment ℝ x y) z :=
    (hseg x hx y hy heq z hz).1.sub L.hasFDerivAt.hasFDerivWithinAt
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hsub (fun z hz => (hseg x hx y hy heq z hz).2) (left_mem_segment ℝ x y)
    (right_mem_segment ℝ x y)
  have hidentity : F y - L y - (F x - L x) = L (x - y) := by
    rw [heq, map_sub]
    abel
  rw [hidentity, norm_sub_rev y x] at h
  have hc := (hL (x - y)).trans h
  by_contra hne
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_right hcb hn)

/-- For a fixed number of chart variables, sufficiently small operator
perturbations preserve half the absolute determinant of the linear chart. -/
theorem cut_chart_eventually_det_lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] E) (hL : L.det ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : E →L[ℝ] E, ‖D - L‖ < δ → |L.det| / 2 ≤ |D.det| := by
  have habs : 0 < |L.det| := abs_pos.mpr hL
  have hcont : Continuous (fun l : E →L[ℝ] E => |l.det|) := ContinuousLinearMap.continuous_det.abs
  have hnear : ∀ᶠ D : E →L[ℝ] E in 𝓝 L, |L.det| / 2 < |D.det| :=
    hcont.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, fun D hD => le_of_lt (hball ?_)⟩
  exact Metric.mem_ball.mpr (by rwa [dist_eq_norm])

end RieszChaos.ProofsB
