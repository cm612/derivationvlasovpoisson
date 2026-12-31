module

public import RieszChaos.ProofsB.Cut.DiscardCancellation
public import RieszChaos.Proofs.Centring

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

noncomputable def cut_discard_force (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (y : Pos) :=
  χ (‖y‖ / R) • rieszKernel α y

theorem cut_discard_force_odd (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (y : Pos) :
    cut_discard_force α χ R (-y) = -cut_discard_force α χ R y := by
  simp [cut_discard_force, rieszKernel_neg, smul_neg]

theorem cut_discard_force_meas {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (α : ℝ) {R : ℝ} (hR : 0 < R) : Measurable (cut_discard_force α χ R) := by
  have hc := hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _)
    (fun x : Pos => div_nonneg (norm_nonneg x) hR.le)
  exact hc.measurable.smul (pr_rieszKernel_measurable α)

/-- The discarded spatial force is integrable and its first radial
moment costs at most the square of the cutoff radius. -/
theorem cut_discard_force_moment {α : ℝ} (hα : IsRieszExponent α) (hα₂ : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hRp : 0 < R) (hR : 2*R ≤ 1) :
    let K := cut_discard_force α χ R
    Integrable K ∧ Integrable (fun y => ‖y‖ * ‖K y‖) ∧
    (∫ y : Pos, ‖y‖ * ‖K y‖) ≤ (16 * Real.pi / (3-α)) * R^2 := by
  intro K
  let B := Metric.ball (0 : Pos) (2*R)
  let U := B.indicator (fun y : Pos => ‖y‖^(-α))
  have h2R : 0 < 2*R := by positivity
  have hm := cut_discard_force_meas hχ α hRp
  have hU : Integrable U := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
    (CoulombCutoff.integrableOn_rpow_norm_ball (s := α) (by linarith [hα.2]) h2R)
  have hU₀ (y : Pos) : 0 ≤ U y := by
    apply Set.indicator_nonneg
    exact fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hpoint (y : Pos) : ‖K y‖ ≤ U y := by
    by_cases hy : y ∈ B
    · have hc := div_nonneg (norm_nonneg y) hRp.le
      change ‖χ (‖y‖/R) • rieszKernel α y‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (hχ.nonneg hc), show U y = ‖y‖^(-α) from indicator_of_mem hy _]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one hc)).trans (pr_norm_riesz_le hα y)
    · have hn : 2*R ≤ ‖y‖ := le_of_not_gt (by simpa only [B, Metric.mem_ball, dist_zero_right] using hy)
      have hz := hχ.eq_zero _ ((le_div_iff₀ hRp).2 hn)
      change ‖χ (‖y‖/R) • rieszKernel α y‖ ≤ _
      rw [hz, zero_smul, norm_zero]
      exact hU₀ y
  have hw (y : Pos) : ‖y‖ * ‖K y‖ ≤ 2*R * U y := by
    by_cases hy : y ∈ B
    · have hn : ‖y‖ < 2*R := by simpa only [B, Metric.mem_ball, dist_zero_right] using hy
      exact mul_le_mul hn.le (hpoint y) (norm_nonneg _) h2R.le
    · have hz : U y = 0 := indicator_of_notMem hy _
      have hk : ‖K y‖ = 0 := le_antisymm (hz ▸ hpoint y) (norm_nonneg _)
      simp [hk,hz]
  have hi : Integrable K := hU.mono' hm.aestronglyMeasurable (ae_of_all _ hpoint)
  have hiw : Integrable (fun y => ‖y‖ * ‖K y‖) := (hU.const_mul (2*R)).mono'
    (measurable_norm.mul hm.norm).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hw y)
  refine ⟨hi,hiw,(integral_mono hiw (hU.const_mul (2*R)) hw).trans ?_⟩
  rw [integral_const_mul]
  unfold U B
  rw [integral_indicator Metric.isOpen_ball.measurableSet,
    CoulombCutoff.integral_rpow_norm_ball (s := α) (by linarith [hα.2]) h2R]
  have hp : 0 < 3-α := by linarith [hα.2]
  calc
    _ = (4 * Real.pi / (3-α)) * (2*R) ^ (4-α) := by
      rw [show (4:ℝ)-α = (3-α)+1 by ring, Real.rpow_add_one h2R.ne']
      ring
    _ ≤ (4 * Real.pi / (3-α)) * (2*R) ^ (2:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h2R hR (by linarith)) (by positivity)
    _ = _ := by rw [Real.rpow_two]; ring

end RieszChaos.ProofsB
