module
public import ThermalChaos.Infra.GreenDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The smooth radial mollifier and its self-convolution. -/
@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal

theorem gd_bump_glue (x : Pos) : bump x = expNegInvGlue (1-‖x‖^2) := by
  unfold bump expNegInvGlue
  have hn := norm_nonneg x
  by_cases h : ‖x‖ < 1
  · rw [if_pos h,if_neg (by nlinarith)]
  · rw [if_neg h,if_pos (by nlinarith [le_of_not_gt h])]

theorem gd_bump_smooth : ContDiff ℝ (⊤ : ℕ∞) bump := by
  have he : bump = fun x => expNegInvGlue (1-‖x‖^2) := funext gd_bump_glue
  rw [he]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem gd_bump_nonneg (x : Pos) : 0 ≤ bump x := by
  rw [gd_bump_glue]
  exact expNegInvGlue.nonneg _

theorem gd_bump_zero {x : Pos} (hx : 1 ≤ ‖x‖) : bump x = 0 := by
  unfold bump
  exact if_neg (not_lt.mpr hx)

theorem gd_bump_compact : HasCompactSupport bump := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Pos) 1) isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hn : bump x ≠ 0 := hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  exact hn (gd_bump_zero h.le)

theorem gd_bump_mass_pos : 0 < ∫ x, bump x := by
  apply integral_pos_of_integrable_nonneg_ne_zero gd_bump_smooth.continuous
    (gd_bump_smooth.continuous.integrable_of_hasCompactSupport gd_bump_compact) gd_bump_nonneg (x := 0)
  simp [bump,Real.exp_ne_zero]

theorem gd_eta_facts (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (eta a) ∧ (∀ x, 0 ≤ eta a x) ∧ (∀ x y, ‖x‖ = ‖y‖ → eta a x = eta a y) ∧
      (∀ x, a ≤ ‖x‖ → eta a x = 0) ∧ HasCompactSupport (eta a) ∧ ∫ x, eta a x = 1 := by
  have hden : 0 < a^3*(∫ y,bump y) := mul_pos (pow_pos ha _) gd_bump_mass_pos
  have hz (x : Pos) (hx : a ≤ ‖x‖) : eta a x = 0 := by
    unfold eta
    rw [gd_bump_zero (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_eq_div]; exact (one_le_div ha).2 hx),zero_div]
  refine ⟨(gd_bump_smooth.comp (contDiff_id.const_smul _)).div_const _,
    fun x => div_nonneg (gd_bump_nonneg _) hden.le,?_,hz,?_,?_⟩
  · intro x y hxy
    unfold eta bump
    rw [norm_smul,norm_smul,hxy]
  · apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Pos) a) isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hn : eta a x ≠ 0 := hx
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    exact hn (hz x h.le)
  · unfold eta
    simp only [div_eq_mul_inv]
    rw [integral_mul_const]
    have hi := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Pos)) bump a⁻¹ (hR := inv_nonneg.mpr ha.le)
    rw [hi]
    simp only [finrank_euclideanSpace_fin,smul_eq_mul,inv_pow,inv_inv]
    exact mul_inv_cancel₀ hden.ne'

theorem gd_eta_integrable (a : ℝ) (ha : 0 < a) : Integrable (eta a) :=
  (gd_eta_facts a ha).1.continuous.integrable_of_hasCompactSupport (gd_eta_facts a ha).2.2.2.2.1

private theorem gd_nu_convolution (a : ℝ) :
    nu a = MeasureTheory.convolution (eta a) (eta a) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  unfold nu MeasureTheory.convolution
  congr 1
  funext y
  change eta a (x-y)*eta a y = eta a y*eta a (x-y)
  ring

theorem gd_nu_facts (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (nu a) ∧ (∀ x, 0 ≤ nu a x) ∧ (∀ x y, ‖x‖ = ‖y‖ → nu a x = nu a y) ∧
      (∀ x, 2 * a ≤ ‖x‖ → nu a x = 0) ∧ HasCompactSupport (nu a) ∧ ∫ x, nu a x = 1 := by
  obtain ⟨hc,hn,hr,hz,hcomp,hm⟩ := gd_eta_facts a ha
  have hi := gd_eta_integrable a ha
  have hnc : ContDiff ℝ (⊤ : ℕ∞) (nu a) := by
    rw [gd_nu_convolution]
    exact hcomp.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hi.locallyIntegrable hc
  have hn0 (x : Pos) : 0 ≤ nu a x := by
    unfold nu
    exact integral_nonneg (fun y => mul_nonneg (hn _) (hn _))
  have hz0 (x : Pos) (hx : 2*a ≤ ‖x‖) : nu a x = 0 := by
    unfold nu
    have he (y : Pos) : eta a (x-y)*eta a y = 0 := by
      by_cases hy : a ≤ ‖y‖
      · rw [hz y hy,mul_zero]
      · have hh := norm_add_le (x-y) y
        rw [sub_add_cancel] at hh
        rw [hz (x-y) (by linarith),zero_mul]
    simp only [he,integral_zero]
  refine ⟨hnc,hn0,?_,hz0,?_,?_⟩
  · intro x y hxy
    let R := (ℝ ∙ (x-y))ᗮ.reflection
    have hR : R x = y := Submodule.reflection_sub hxy
    have hmp := R.measurePreserving
    have hEq : (fun z => eta a (y-R z)*eta a (R z)) = fun z => eta a (x-z)*eta a z := by
      funext z
      rw [← hR,← map_sub,hr _ _ (R.norm_map _),hr _ _ (R.norm_map _)]
    unfold nu
    have hh := hmp.integral_comp R.toHomeomorph.measurableEmbedding (fun z => eta a (y-z)*eta a z)
    rw [hEq] at hh
    exact hh
  · apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Pos) (2*a)) isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hn' : nu a x ≠ 0 := hx
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    exact hn' (hz0 x h.le)
  · rw [gd_nu_convolution,integral_convolution _ hi hi,hm]
    norm_num

end ThermalChaos.GreenProofs
