module

public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.MaxwellLayer.MxeD

/-! # Characteristics and the Lagrangian form of the means of `Y`

With the Vlasov frame `Φ`, the time-`t` means of `Y(x - ·)` against `f_t dz` are the means against
`f_0 dz` of `Y(x - position (Φ t 0 z))`, and the characteristic positions and velocities are
differentiable within the interval with bounded velocity. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

variable {T : ℝ} {f : ℝ → Phase → ℝ}

theorem mxe_convex_interval (T : ℝ) : Convex ℝ (profileTimeInterval T) :=
  convex_Icc _ _

theorem mxe_zero_mem (h : PolyProfile T f) : (0 : ℝ) ∈ profileTimeInterval T :=
  ⟨le_rfl, by linarith [h.hT]⟩

/-- The positions of a characteristic are differentiable within the interval with the velocity as
derivative. -/
theorem mxe_pos_hasDerivWithin {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (h : PolyProfile T f) (z : Phase) :
    HasDerivWithinAt (fun r : ℝ => position (Φ r 0 z)) (velocity (Φ t 0 z))
      (profileTimeInterval T) t := by
  have hd := hΦ.characteristics.deriv t ht 0 (mxe_zero_mem h) z
  exact hd.fst

/-- The velocities of a characteristic are differentiable within the interval, with derivative
the Riesz field along the characteristic. -/
theorem mxe_vel_hasDerivWithin {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (h : PolyProfile T f) (z : Phase) :
    HasDerivWithinAt (fun r : ℝ => velocity (Φ r 0 z)) (rieszField 2 f t (position (Φ t 0 z)))
      (profileTimeInterval T) t := by
  have hd := hΦ.characteristics.deriv t ht 0 (mxe_zero_mem h) z
  exact hd.snd

/-- The velocities along a characteristic grow at most linearly in time. -/
theorem mxe_vel_bound {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) (h : PolyProfile T f) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocity (Φ t 0 z)‖ ≤ ‖velocity z‖ + E := by
  obtain ⟨C, hC, hb⟩ := h.field_boundedLipschitz.bounded
  refine ⟨C * (T + 1), mul_nonneg hC (by linarith [h.hT]), fun t ht z => ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => velocity (Φ r 0 z)) (f' := fun t => rieszField 2 f t (position (Φ t 0 z)))
    (C := C) (fun u hu => mxe_vel_hasDerivWithin hΦ hu h z)
    (fun u hu => hb u hu (Φ u 0 z)) (mxe_convex_interval T) (mxe_zero_mem h) ht
  have hid : Φ 0 0 z = z := hΦ.characteristics.identity 0 (mxe_zero_mem h) z
  simp only [hid] at hmvt
  have h1 : ‖velocity (Φ t 0 z)‖ ≤ ‖velocity z‖ + ‖velocity (Φ t 0 z) - velocity z‖ := by
    have := norm_sub_norm_le (velocity (Φ t 0 z)) (velocity z)
    linarith [norm_sub_rev (velocity (Φ t 0 z)) (velocity z), this]
  have hT : ‖t - 0‖ ≤ T + 1 := by
    rw [sub_zero, Real.norm_eq_abs, abs_le]
    obtain ⟨h0, h1'⟩ := ht
    constructor <;> linarith
  have h2 : C * ‖t - 0‖ ≤ C * (T + 1) := mul_le_mul_of_nonneg_left hT hC
  linarith [hmvt, h2, h1]

/-- The positions of a characteristic are continuous in time on the interval. -/
theorem mxe_pos_continuousOn {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ)
    (h : PolyProfile T f) (z : Phase) :
    ContinuousOn (fun r : ℝ => position (Φ r 0 z)) (profileTimeInterval T) := fun t ht =>
  (mxe_pos_hasDerivWithin hΦ ht h z).continuousWithinAt

/-- The mean of `Y(x - ·)` against `f_t dz` in the Lagrangian form along the frame. -/
theorem mxe_mean_eq {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫ w, Y χ τ r (x - position w) ∂(vlasovMeasure f t) =
      ∫ z, Y χ τ r (x - position (Φ t 0 z)) ∂(vlasovMeasure f 0) := by
  have hmp := hΦ.pushes_measure t ht
  have hcont : Continuous (fun w : Phase => Y χ τ r (x - position w)) :=
    ((mxe_Y_contDiff hχ hτ hr hrτ).continuous).comp
      (continuous_const.sub (continuous_fst))
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]

/-- The double mean of `Y` in the Lagrangian form along the frame. -/
theorem mxe_double_eq {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) (h : PolyProfile T f) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    ∫ z, (∫ w, Y χ τ r (position z - position w) ∂(vlasovMeasure f t)) ∂(vlasovMeasure f t) =
      ∫ p : Phase × Phase, Y χ τ r (position (Φ t 0 p.1) - position (Φ t 0 p.2))
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hmp := hΦ.pushes_measure t ht
  have hY : Continuous (Y χ τ r) := (mxe_Y_contDiff hχ hτ hr hrτ).continuous
  have hinner : ∀ z : Phase, (∫ w, Y χ τ r (position z - position w) ∂(vlasovMeasure f t)) =
      ∫ w, Y χ τ r (position z - position (Φ t 0 w)) ∂(vlasovMeasure f 0) :=
    fun z => mxe_mean_eq hχ hτ hr hrτ hΦ ht (position z)
  haveI := mxe_prob_zero h
  have hPm : Measurable (fun w : Phase => position (Φ t 0 w)) :=
    measurable_fst.comp hmp.measurable
  have hF : Continuous (fun z : Phase => ∫ w, Y χ τ r (position z - position (Φ t 0 w))
      ∂(vlasovMeasure f 0)) := by
    refine continuous_of_dominated (bound := fun _ => r⁻¹) (fun z => ?_) (fun z => ?_)
      (integrable_const _) (ae_of_all _ fun w => ?_)
    · exact (hY.measurable.comp (measurable_const.sub hPm)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => by
        have := mxe_Y_abs_le hχ hτ hr hrτ (position z - position (Φ t 0 w))
        simpa [Real.norm_eq_abs] using this
    · exact (hY.comp (continuous_fst.sub continuous_const))
  have hint : Integrable (fun p : Phase × Phase =>
      Y χ τ r (position (Φ t 0 p.1) - position (Φ t 0 p.2)))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine (integrable_const r⁻¹).mono' ?_ ?_
    · exact (hY.measurable.comp ((measurable_fst.comp (hmp.measurable.comp measurable_fst)).sub
        (measurable_fst.comp (hmp.measurable.comp measurable_snd)))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => by
        have := mxe_Y_abs_le hχ hτ hr hrτ (position (Φ t 0 p.1) - position (Φ t 0 p.2))
        simpa [Real.norm_eq_abs] using this
  simp_rw [hinner]
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable,
    integral_prod _ hint]

end ProofsB.Mxw
end RieszChaos
