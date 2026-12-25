module

public import RieszChaos.ProofsB.Mid.MidDoubleProjectionAbs

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Positive chord envelope, integrated under any s-finite law.
The unit interval introduces no factor; a uniform per-lambda
lintegral estimate is transferred directly to the chord. -/
theorem mid_chord_lintegral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (W : X→ℝ) (D : ℝ→X→ℝ) (hW : Measurable W) (hD : Measurable (Function.uncurry D))
    (hW0 : ∀ x,0≤W x) (hD0 : ∀ t x,0≤D t x)
    {C : ℝ} (hC : 0≤C) (hDb : ∀ t x,D t x≤C) (Q : ℝ≥0∞)
    (hrow : ∀ t∈Ioc (0:ℝ) 1,∫⁻ x,ENNReal.ofReal (W x*D t x) ∂μ≤Q) :
    (∫⁻ x,ENNReal.ofReal (W x*(∫ t in (0:ℝ)..1,D t x)) ∂μ)≤Q := by
  let τ := volume.restrict (Ioc (0:ℝ) 1)
  haveI : IsProbabilityMeasure τ := ⟨by unfold τ; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; norm_num⟩
  have hI (x : X) : Integrable (fun t=>D t x) τ :=
    (integrable_const C).mono' ((hD.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (hD0 t x)]; exact hDb t x)
  have hEq (x : X) : ENNReal.ofReal (W x*(∫ t in (0:ℝ)..1,D t x))=
      ∫⁻ t,ENNReal.ofReal (W x*D t x) ∂τ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    change ENNReal.ofReal (W x*(∫ t,D t x ∂τ))=_
    rw [←integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal ((hI x).const_mul _) (ae_of_all _ fun t=>mul_nonneg (hW0 x) (hD0 t x))
  simp_rw [hEq]
  have hm : Measurable (fun q : ℝ×X=>ENNReal.ofReal (W q.2*D q.1 q.2)) :=
    ((hW.comp measurable_snd).mul hD).ennreal_ofReal
  have hm' : Measurable (Function.uncurry (fun (x : X) (t : ℝ)=>ENNReal.ofReal (W x*D t x))) := hm.comp measurable_swap
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : ℝ,Q ∂τ := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hrow t ht)
    _ = Q := by simp

end RieszChaos.ProofsB
