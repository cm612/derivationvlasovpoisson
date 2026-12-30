module

public import RieszChaos.ProofsB.InfoData.VariantForceRow
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.ProofsB.RieszFlowPotential

/-! # Strong local kernel convergence for the actual subcritical variants -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set Metric MeasureTheory RieszChaos.Proofs
open scoped Topology

private theorem variant_kernel_eq_uncut_of_far (α ρ : ℝ) {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hρ : 0 ≤ ρ) (z : Pos) (hz : 2*ρ ≤ ‖z‖) :
    variantKernel α ρ χ z=rieszKernel α z := by
  rcases hρ.eq_or_lt with hr|hr
  · simp [←hr]
  · rw [variantKernel_of_pos hr,hχ.eq_one _ ((le_div_iff₀ hr).2 hz),one_smul]

theorem variant_kernel_local_convergence (a r : ℕ→ℝ) {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (ha : Tendsto a atTop (𝓝 2)) (hr : Tendsto r atTop (𝓝 0))
    (ha₂ : ∀ᶠ n in atTop,1<a n ∧ a n ≤ 2) (hr₀ : ∀ᶠ n in atTop,0 ≤ r n) :
    Tendsto (fun n=>∫ z in ball (0:Pos) 1,‖variantKernel (a n) (r n) χ z-rieszKernel 2 z‖)
      atTop (𝓝 0) := by
  let μ := (volume : Measure Pos).restrict (ball (0:Pos) 1)
  have hp (z : Pos) : Tendsto (fun n=>variantKernel (a n) (r n) χ z) atTop (𝓝 (rieszKernel 2 z)) := by
    by_cases hz : z=0
    · subst z
      simp [rieszKernel_zero]
    have hz₀ : 0<‖z‖ := norm_pos_iff.mpr hz
    have he : (fun n=>rieszKernel (a n) z)=ᶠ[atTop] (fun n=>variantKernel (a n) (r n) χ z) := by
      filter_upwards [hr₀,hr.eventually (eventually_lt_nhds (show 0<‖z‖/2 by positivity))] with n hn hs
      exact (variant_kernel_eq_uncut_of_far (a n) (r n) hχ hn z (by linarith)).symm
    apply Tendsto.congr' he
    simp only [rieszKernel_of_ne_zero _ hz,Real.rpow_def_of_pos hz₀]
    exact (Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds.add ha).neg).const_mul (Real.log ‖z‖))).smul tendsto_const_nhds
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun z=>‖variantKernel (a n) (r n) χ z-rieszKernel 2 z‖) μ := by
    filter_upwards [hr₀] with n hn
    have hK : Measurable (fun z=>variantKernel (a n) (r n) χ z) := by
      rcases hn.eq_or_lt with hr|hr
      · simp only [←hr,variantKernel_of_zero_cutoff]
        exact measurable_rieszKernel _
      · simp only [variantKernel_of_pos hr]
        exact ((hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _)
          (fun z=>div_nonneg (norm_nonneg z) hr.le)).measurable.smul (measurable_rieszKernel _))
    exact (hK.sub (measurable_rieszKernel 2)).norm.aestronglyMeasurable
  have hInt : Integrable (fun z : Pos=>2*‖rieszKernel 2 z‖+1) μ := by
    have hh := (integrable_indicator_iff measurableSet_ball).1 (pr_q_integrable (show IsRieszExponent (2:ℝ) by norm_num [IsRieszExponent]))
    exact (hh.const_mul _).add (integrableOn_const (measure_ball_lt_top (μ:=volume) (x:=(0:Pos)) (r:=1)).ne)
  have hB : ∀ᶠ n in atTop, ∀ᵐ z ∂μ,
      ‖‖variantKernel (a n) (r n) χ z-rieszKernel 2 z‖‖≤2*‖rieszKernel 2 z‖+1 := by
    filter_upwards [ha₂,hr₀] with n hn hr
    exact Filter.Eventually.of_forall fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have h := w1_variant_kernel_dom (a n) (r n) χ hχ hn hr z
      linarith [norm_sub_le (variantKernel (a n) (r n) χ z) (rieszKernel 2 z)]
  have hLim : ∀ᵐ z ∂μ,Tendsto (fun n=>‖variantKernel (a n) (r n) χ z-rieszKernel 2 z‖) atTop (𝓝 (0:ℝ)) :=
    Filter.Eventually.of_forall fun z=>by
      simpa only [sub_self,norm_zero] using ((hp z).sub (tendsto_const_nhds (x:=rieszKernel 2 z))).norm
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun z : Pos=>2*‖rieszKernel 2 z‖+1) hm hB hInt hLim

end RieszChaos.ProofsB
