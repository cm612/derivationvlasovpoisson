module
public import RieszChaos.ProofsB.InfoData.VariantOperatorCutoffKernel
public import RieszChaos.ProofsB.KernelGeometry
public import RieszChaos.ProofsB.InfoData.AffinityForceRow

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric
open scoped ENNReal

/-- Actual omitted-core Schur force row for the auxiliary cutoff.
The coefficient is uniform in α≤2 and in the original physical cutoff. -/
theorem w1_variant_aux_force_row {α ρ d : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hd : 0<d) (hd' : 2*d≤1) {f : ℝ → Phase → ℝ} (t F : ℝ) (hF : 0≤F)
    (hfm : Measurable (f t)) (hp : ∀ z,0≤f t z)
    (hi : ∀ x : Pos,Integrable (fun v : Pos=>f t (x,v)))
    (hcap : ∀ x,spatialDensity f t x≤F) (x : Pos) :
    (∫⁻ z : Phase,ENNReal.ofReal ‖variantKernel α ρ χ (x-z.1)-w1VariantAuxKernel α ρ d χ (x-z.1)‖
      ∂vlasovMeasure f t)≤ENNReal.ofReal (8*Real.pi*F*d) := by
  let G : Pos→ENNReal := fun y=>ENNReal.ofReal ((ball (0:Pos) (2*d)).indicator (fun y=>‖rieszKernel 2 y‖) y)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    ((RieszChaos.Proofs.pr_rieszKernel_measurable 2).norm.indicator measurableSet_ball)
  have hGx : Measurable (fun y=>G (x-y)) := hG.comp (measurable_const.sub measurable_id)
  have hInt : IntegrableOn (fun y : Pos=>‖rieszKernel 2 y‖) (ball (0:Pos) (2*d)) volume := by
    refine integrableOn_ball_of_norm_le_rpow (μ:=(volume : Measure Pos))
      (f:=fun y : Pos=>‖rieszKernel 2 y‖) (C:=1) (α:=2) (r:=2*d) ?_ ?_ ?_ ?_
    · simp
    · norm_num
    · exact ae_of_all _ fun y=>by
        rw [norm_norm]
        by_cases he : y=0
        · simp [he,rieszKernel_zero]
        · rw [norm_rieszKernel 2 he]; simp
    · exact ((RieszChaos.Proofs.pr_rieszKernel_measurable 2).norm).aestronglyMeasurable
  have hGint : ∫⁻ y,G y=ENNReal.ofReal (8*Real.pi*d) := by
    unfold G
    have he : (fun y : Pos=>ENNReal.ofReal ((ball (0:Pos) (2*d)).indicator (fun y=>‖rieszKernel 2 y‖) y)) =
      (ball (0:Pos) (2*d)).indicator (fun y=>ENNReal.ofReal ‖rieszKernel 2 y‖) := by
      funext y; by_cases hy : y∈ball (0:Pos) (2*d) <;> simp [hy]
    rw [he,lintegral_indicator measurableSet_ball,←ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _=>norm_nonneg _),
      RieszChaos.Geometry.integral_ball_norm_rieszKernel_two (by positivity)]
    congr 1; ring
  calc
    _≤∫⁻ z : Phase,G (x-position z) ∂oneParticleMeasure (f t) := by
      apply lintegral_mono
      intro z
      exact ENNReal.ofReal_le_ofReal (w1_variant_aux_kernel_error hχ hα hρ hd hd' _)
    _=∫⁻ y : Pos,G (x-y)*ENNReal.ofReal (spatialDensity f t y) := by
      rw [w1_lintegral_position_density hfm hGx]
      apply lintegral_congr
      intro y
      rw [←ofReal_integral_eq_lintegral_ofReal (hi y) (ae_of_all _ fun v=>hp (y,v))]
      rfl
    _≤∫⁻ y : Pos,ENNReal.ofReal F*G (x-y) := by
      apply lintegral_mono
      intro y
      change G (x-y)*ENNReal.ofReal (spatialDensity f t y)≤ENNReal.ofReal F*G (x-y)
      rw [mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hcap y)) le_rfl
    _=ENNReal.ofReal (8*Real.pi*F*d) := by
      rw [lintegral_const_mul _ hGx,lintegral_sub_left_eq_self _ x,hGint,←ENNReal.ofReal_mul hF]
      congr 1; ring

end RieszChaos.ProofsB
