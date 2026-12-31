module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import RieszChaos.Setting.Prelude
public import RieszChaos.Proofs.Centring

/-!
# zsp_11: `C¹` regularity of `z ↦ ∫ φ(u) Q(z,u) dμ(u)` with bounded support of `φ`

If `φ` is continuous, `0 ≤ φ ≤ 1`, vanishes outside a ball of radius `R`, and `Q` is jointly `C¹`
with `Q(z,·)` integrable, then `z ↦ ∫ φ(u) Q(z,u) dμ(u)` is `C¹`. The domination uses the
compactness of `closedBall z₀ 1 × closedBall 0 R`.
-/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace RieszChaos.ProofsB

/-- A continuous factor in `[0,1]` times an integrable function is integrable. -/
theorem zsp11_integrable_mul_cont {μ : Measure RieszChaos.Phase} {φ : RieszChaos.Phase → ℝ}
    (hφc : Continuous φ) (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) {g : RieszChaos.Phase → ℝ}
    (hg : Integrable g μ) (hgm : Continuous g) :
    Integrable (fun u => φ u * g u) μ := by
  refine hg.norm.mono' (hφc.mul hgm).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hφ1 u)

theorem zsp11_I_contDiff {μ : Measure RieszChaos.Phase} [IsFiniteMeasure μ]
    {φ : RieszChaos.Phase → ℝ} (hφc : Continuous φ) (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    {R : ℝ} (hφR : ∀ u, φ u ≠ 0 → ‖u‖ ≤ R)
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2))
    (hQi : ∀ z, Integrable (fun u => Q z u) μ) :
    ContDiff ℝ 1 (fun z : RieszChaos.Phase => ∫ u, φ u * Q z u ∂μ) ∧
    (∀ z : RieszChaos.Phase, HasFDerivAt (fun z : RieszChaos.Phase => ∫ u, φ u * Q z u ∂μ)
      (∫ u, (φ u • (fderiv ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) (z, u)).comp
        ((ContinuousLinearMap.id ℝ RieszChaos.Phase).prod 0) : RieszChaos.Phase →L[ℝ] ℝ) ∂μ) z) ∧
    ∀ z : RieszChaos.Phase, Integrable (fun u => (φ u • (fderiv ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) (z, u)).comp
        ((ContinuousLinearMap.id ℝ RieszChaos.Phase).prod 0) : RieszChaos.Phase →L[ℝ] ℝ)) μ := by
  set Qj : RieszChaos.Phase × RieszChaos.Phase → ℝ := fun p => Q p.1 p.2 with hQj
  have hdiff : Differentiable ℝ Qj := hQ.differentiable (by norm_num)
  have hfc : Continuous (fderiv ℝ Qj) := hQ.continuous_fderiv (by norm_num)
  set e : RieszChaos.Phase →L[ℝ] RieszChaos.Phase × RieszChaos.Phase :=
    (ContinuousLinearMap.id ℝ RieszChaos.Phase).prod 0 with he
  set Ce : ℝ := ‖e‖ with hCe
  have hCe0 : 0 ≤ Ce := norm_nonneg _
  -- the derivative in `z` of `φ(u) Q(z,u)`
  set L : RieszChaos.Phase → RieszChaos.Phase → (RieszChaos.Phase →L[ℝ] ℝ) :=
    fun z u => φ u • (fderiv ℝ Qj (z, u)).comp e with hL
  -- continuity of `u ↦ Q(z,u)` and of `z ↦ Q(z,u)`
  have hQu : ∀ z, Continuous (fun u => Q z u) := fun z =>
    (hdiff.continuous).comp (continuous_const.prodMk continuous_id)
  have hQz : ∀ u, Continuous (fun z => Q z u) := fun u =>
    (hdiff.continuous).comp (continuous_id.prodMk continuous_const)
  have hLu : ∀ z, Continuous (fun u => L z u) := fun z => by
    show Continuous fun u => φ u • (fderiv ℝ Qj (z, u)).comp e
    exact Continuous.smul hφc
      ((hfc.comp ((continuous_const : Continuous fun _ : RieszChaos.Phase => z).prodMk continuous_id)).clm_comp (continuous_const : Continuous fun _ : RieszChaos.Phase => e))
  have hLz : ∀ u, Continuous (fun z => L z u) := fun u => by
    show Continuous fun z => φ u • (fderiv ℝ Qj (z, u)).comp e
    exact Continuous.smul (continuous_const : Continuous fun _ : RieszChaos.Phase => φ u)
      ((hfc.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : RieszChaos.Phase => u))).clm_comp (continuous_const : Continuous fun _ : RieszChaos.Phase => e))
  -- the derivative of `z ↦ φ(u) Q(z,u)`
  have hHas : ∀ z u, HasFDerivAt (fun z => φ u * Q z u) (L z u) z := by
    intro z u
    have h1 : HasFDerivAt (fun z : RieszChaos.Phase => ((z, u) : RieszChaos.Phase × RieszChaos.Phase))
        e z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const u z)
    have h2 : HasFDerivAt Qj (fderiv ℝ Qj (z, u)) (z, u) := (hdiff (z, u)).hasFDerivAt
    have h3 : HasFDerivAt (Qj ∘ fun z : RieszChaos.Phase => ((z, u) : RieszChaos.Phase × RieszChaos.Phase))
        ((fderiv ℝ Qj (z, u)).comp e) z := h2.comp z h1
    have h4 := h3.const_mul (φ u)
    exact h4
  -- uniform bound of the derivative on a neighbourhood
  have hbound : ∀ z0 : RieszChaos.Phase, ∃ bd : ℝ, ∀ z ∈ ball z0 1, ∀ u, ‖L z u‖ ≤ bd := by
    intro z0
    obtain ⟨B, hB⟩ := ((isCompact_closedBall z0 1).prod
      (isCompact_closedBall (0 : RieszChaos.Phase) R)).exists_bound_of_continuousOn
      hfc.continuousOn
    refine ⟨max B 0 * Ce, fun z hz u => ?_⟩
    by_cases hu : φ u = 0
    · simp only [hL, hu, zero_smul, norm_zero]
      exact mul_nonneg (le_max_right _ _) hCe0
    · have hu' : ‖u‖ ≤ R := hφR u hu
      have hzmem : z ∈ closedBall z0 1 := ball_subset_closedBall hz
      have hpmem : (z, u) ∈ closedBall z0 1 ×ˢ closedBall (0 : RieszChaos.Phase) R :=
        ⟨hzmem, by simpa using hu'⟩
      have hB' : ‖fderiv ℝ Qj (z, u)‖ ≤ max B 0 := (hB (z, u) hpmem).trans (le_max_left _ _)
      have hn : ‖(fderiv ℝ Qj (z, u)).comp e‖ ≤ ‖fderiv ℝ Qj (z, u)‖ * Ce :=
        ContinuousLinearMap.opNorm_comp_le _ _
      simp only [hL, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 u)]
      calc φ u * ‖(fderiv ℝ Qj (z, u)).comp e‖ ≤ 1 * (max B 0 * Ce) := by
            apply mul_le_mul (hφ1 u) (hn.trans (mul_le_mul_of_nonneg_right hB' hCe0))
              (norm_nonneg _) (zero_le_one)
        _ = max B 0 * Ce := one_mul _
  -- derivative at every point, by dominated differentiation on a unit ball
  have hfd : ∀ z0, HasFDerivAt (fun z => ∫ u, φ u * Q z u ∂μ) (∫ u, L z0 u ∂μ) z0 := by
    intro z0
    obtain ⟨bd, hbd⟩ := hbound z0
    have hmeasF : ∀ᶠ z in 𝓝 z0, AEStronglyMeasurable (fun u => φ u * Q z u) μ :=
      Eventually.of_forall fun z => (hφc.mul (hQu z)).aestronglyMeasurable
    have hint : Integrable (fun u => φ u * Q z0 u) μ :=
      zsp11_integrable_mul_cont hφc hφ0 hφ1 (hQi z0) (hQu z0)
    have hmeasF' : AEStronglyMeasurable (fun u => L z0 u) μ :=
      (hLu z0).aestronglyMeasurable
    have hb : ∀ᵐ u ∂μ, ∀ z ∈ ball z0 1, ‖L z u‖ ≤ (fun _ => bd) u :=
      Eventually.of_forall fun u z hz => hbd z hz u
    have hbi : Integrable (fun _ : RieszChaos.Phase => bd) μ := integrable_const bd
    have hdiffA : ∀ᵐ u ∂μ, ∀ z ∈ ball z0 1, HasFDerivAt (fun z => φ u * Q z u) (L z u) z :=
      Eventually.of_forall fun u z _ => hHas z u
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z0 one_pos) hmeasF hint
      hmeasF' hb hbi hdiffA
  -- continuity of the derivative
  have hcont : Continuous (fun z => ∫ u, L z u ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro z0
    obtain ⟨bd, hbd⟩ := hbound z0
    refine continuousAt_of_dominated (bound := fun _ => bd) ?_ ?_ (integrable_const bd) ?_
    · exact Eventually.of_forall fun z => (hLu z).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds z0 one_pos] with z hz
      exact Eventually.of_forall fun u => hbd z hz u
    · exact Eventually.of_forall fun u => (hLz u).continuousAt
  have hint : ∀ z, Integrable (fun u => L z u) μ := fun z => by
    obtain ⟨bd, hbd⟩ := hbound z
    exact Integrable.mono' (integrable_const bd) (hLu z).aestronglyMeasurable
      (Eventually.of_forall fun u => hbd z (mem_ball_self one_pos) u)
  refine ⟨?_, fun z => hfd z, fun z => hint z⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (hfd z).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (fun z => ∫ u, φ u * Q z u ∂μ) =
      fun z => ∫ u, L z u ∂μ := by
    funext z
    exact (hfd z).fderiv
  rw [hfderiv]
  exact hcont

end RieszChaos.ProofsB
